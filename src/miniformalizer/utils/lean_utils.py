from src.tools.proof_utils import split_header_body
from src.prompts.error_messages import ERROR_LINE_MESSAGE, FULL_ERROR_MESSAGE
from typing import List, Tuple
import re
from typing import Optional, List, Dict, Any, Tuple

def extract_all_error_messages(responses, proofs):
    num_responses = len(responses.results)
    all_error_messages = []
    for i in range(num_responses):
        i_error_msgs = []
        if not responses.results[i].response:
            error_message = f"Proof: {proofs[i]}\nError: Timed out"
            all_error_messages.append(error_message)
            continue
        if 'messages' in responses.results[i].response:
            messages = responses.results[i].response['messages']
        else:

            if 'error' in responses.results[i].response:
                error = responses.results[i].response['error']
            else:
                error = "Timed out"
            error_message = f"Proof: {proofs[i]}\nError: {error}"
            all_error_messages.append(error_message)
            continue

        _, body = split_header_body(proofs[i])
        body_lines = body.split('\n')

        error_lines_messages = []
        for message in messages:
            if message['severity'] == 'error':
                error_message = message['data']

                start_pos_line = message['pos']['line'] - 1

                if 'endPos' in message and message['endPos'] is not None:
                    end_pos_line = message['endPos']['line'] - 1

                    if start_pos_line >= 0 and start_pos_line < len(body_lines) and end_pos_line >= 0 and end_pos_line < len(body_lines):

                        proof_segment = "\n".join(body_lines[start_pos_line:end_pos_line+1])
                    elif start_pos_line >= 0 and start_pos_line < len(body_lines):

                        proof_segment = body_lines[start_pos_line]
                    else:
                        proof_segment = "Error: line number out of range"
                else:

                    if start_pos_line >= 0 and start_pos_line < len(body_lines):
                        proof_segment = body_lines[start_pos_line]
                    else:
                        proof_segment = "Error: line number out of range"

                if proof_segment.strip():
                    error_lines_message = ERROR_LINE_MESSAGE.format(
                        error_lines=proof_segment,
                        error_message=error_message,
                        current_state="",
                    )
                else:
                    error_lines_message = ""
                error_lines_messages.append(error_lines_message)

        error_lines_message = "\n".join(error_lines_messages)
        error_message = FULL_ERROR_MESSAGE.format(proof=proofs[i],
                                                  error_lines_message=error_lines_message)
        i_error_msgs.append(error_message)
        i_error_msgs = "\n".join(i_error_msgs)
        all_error_messages.append(i_error_msgs)
    return all_error_messages

def extract_theorem_name(theorem_text: str) -> str:


    text = _remove_comments(theorem_text)

    if "theorem" not in text:
        raise ValueError("No theorem keyword found in theorem declaration")

    name_start = text.find("theorem ") + len("theorem ")
    idx = name_start
    stop_chars = {':', '(', '{', '[', '⦃'}
    while idx < len(theorem_text) and text[idx] != ":" and text[idx] not in stop_chars:
        idx += 1
    name_end = idx
    name = text[name_start:name_end].strip()
    return name

def extract_proof_body_from_theorem(theorem_text: str) -> str:


    _, after = _split_at_first_assignment(theorem_text, return_idx=False)
    proof = after.strip()
    if proof.startswith("by"):
        proof = proof[2:]
    return proof

def extract_all_have_names(text_string: str):


    text_string = _remove_comments(text_string)
    pattern = r'\b'+'have'+r'\b'
    indices = [match.span() for match in re.finditer(pattern, text_string)]
    have_names = []
    stop_chars = {':', '(', '{', '[', '⦃'}
    for (_, end_idx) in indices:
        idx = end_idx
        while idx < len(text_string):
            if text_string[idx] == ':' or text_string[idx] in stop_chars:
                break
            idx += 1
        have_names.append(text_string[end_idx:idx].strip())

    have_names = [name for name in have_names if name]
    return have_names

def replace_have_proofs_with_sorry(theorem_text: str) -> str:

    if not theorem_text or not theorem_text.strip():
        return theorem_text

    lines = theorem_text.split('\n')
    result_lines = []
    i = 0

    while i < len(lines):
        line = lines[i]
        stripped_line = line.strip()

        if not stripped_line or stripped_line.startswith('--'):
            result_lines.append(line)
            i += 1
            continue

        if 'have ' in line:
            have_pos = line.find('have ')

            if (have_pos == 0 or not line[have_pos - 1].isalnum()) and \
               (have_pos + 4 >= len(line) or not line[have_pos + 4].isalnum()):

                have_declaration, next_i = _parse_have_statement(lines, i)

                if have_declaration:

                    prefix = line[:have_pos]

                    result_lines.append(f"{prefix}{have_declaration} := by sorry")

                    i = next_i
                else:

                    result_lines.append(line)
                    i += 1
            else:

                result_lines.append(line)
                i += 1
        else:

            result_lines.append(line)
            i += 1

    return '\n'.join(result_lines)

def _parse_have_statement(lines: List[str], start_idx: int) -> Tuple[str, str, int]:

    if start_idx >= len(lines):
        return "", ":= by", start_idx + 1

    have_line = lines[start_idx]
    have_pos = have_line.find('have ')

    if have_pos == -1:
        return "", ":= by", start_idx + 1

    have_indent = have_pos

    in_let_statement = False
    bracket_stack = []
    bracket_pairs = {'(': ')', '[': ']', '{': '}'}

    declaration_parts = []
    i = start_idx

    while i < len(lines):
        line = lines[i]
        stripped_line = line.strip()
        line_indent = len(line) - len(line.lstrip())

        if stripped_line and line_indent <= have_indent and i > start_idx:
            break

        if i == start_idx:
            line_to_process = line[have_pos:]
        else:
            line_to_process = line

        j = 0
        found_terminal = False
        while j < len(line_to_process):
            char = line_to_process[j]

            if char in bracket_pairs:
                bracket_stack.append(bracket_pairs[char])
            elif char in bracket_pairs.values():
                if bracket_stack and bracket_stack[-1] == char:
                    bracket_stack.pop()

            if j <= len(line_to_process) - 4 and line_to_process[j:j+4] == 'let ':

                if (j == 0 or not line_to_process[j-1].isalnum()) and \
                   (j+4 >= len(line_to_process) or not line_to_process[j+3].isalnum()):
                    in_let_statement = True

            if j < len(line_to_process) - 1 and line_to_process[j:j+2] == ':=':
                if in_let_statement:

                    in_let_statement = False
                elif len(bracket_stack) == 0:

                    if line_to_process[:j].strip():
                        declaration_parts.append(line_to_process[:j])
                    found_terminal = True
                    i += 1
                    break

            j += 1

        if found_terminal:
            break

        declaration_parts.append(line_to_process)
        i += 1

    have_declaration = '\n'.join(part for part in declaration_parts if part).strip()

    while i < len(lines):
        line = lines[i]
        stripped_line = line.strip()
        line_indent = len(line) - len(line.lstrip())

        if stripped_line and line_indent <= have_indent:
            break

        i += 1

    return have_declaration, i

def _split_at_first_assignment(text_input: str, start_idx: int = 0, return_idx: bool = False) -> Tuple[str, str]:


    stack = []
    bracket_pairs = {'(': ')', '[': ']', '{': '}'}

    i = start_idx
    in_let_statement = False
    text = _remove_comments(text_input)
    while i < len(text):
        char = text[i]

        if char in bracket_pairs:
            stack.append(bracket_pairs[char])
        elif char in bracket_pairs.values():
            if stack and stack[-1] == char:
                stack.pop()

        if i <= len(text) - 4 and text[i:i+4] == 'let ':

            if (i == 0 or not text[i-1].isalnum()) and \
                    (i+4 >= len(text) or not text[i+3].isalnum()):
                in_let_statement = True

        if i < len(text) - 1 and text[i:i+2] == ':=':
            if in_let_statement:

                in_let_statement = False
            elif len(stack) == 0:

                before = text[start_idx:i].strip()
                after = text[i + 2:].strip()
                if return_idx:
                    return before, after, i
                else:
                    return before, after

        i += 1

    if return_idx:
        return text, "", None
    else:
        return text, ""

def _remove_all_nontheorem_lines(text):
    all_lines = text.split("\n")
    to_include = []
    for idx, line in enumerate(all_lines):
        if line.startswith('theorem'):
            to_include = all_lines[idx:]
            break
    if not to_include:
        logger.info(100*"?")
        logger.info("Theorem does not have non-theorem lines\n%s", text)
        logger.info(100*"?")
        return None

    new_text = "\n".join(to_include).strip()
    return new_text

def extract_theorem_signature(text):


    new_text = _remove_all_nontheorem_lines(text)
    if not new_text:
        return None, None
    before, _ = _split_at_first_assignment(new_text)

    return before

def normalize_signature(signature: str) -> str:

    if not signature:
        return ""

    normalized = re.sub(r'\s+', ' ', signature.strip())

    operators = [
        (r'\s*=\s*', '='),
        (r'\s*∈\s*', '∈'),
        (r'\s*∏\s*', '∏'),
        (r'\s*∑\s*', '∑'),
        (r'\s*→\s*', '→'),
        (r'\s*←\s*', '←'),
        (r'\s*↔\s*', '↔'),
        (r'\s*%\s*', '%'),
        (r'\s*\|\s*', '|'),
        (r'\s*∣\s*', '∣'),
        (r'\s*∤\s*', '∤'),
    ]

    for pattern, replacement in operators:
        normalized = re.sub(pattern, replacement, normalized)

    brackets = [
        (r'\s*\(\s*', '('),
        (r'\s*\)\s*', ')'),
        (r'\s*\[\s*', '['),
        (r'\s*\]\s*', ']'),
        (r'\s*\{\s*', '{'),
        (r'\s*\}\s*', '}'),
    ]

    for pattern, replacement in brackets:
        normalized = re.sub(pattern, replacement, normalized)

    punctuation = [
        (r'\s*,\s*', ','),
        (r'\s*:\s*', ':'),
        (r'\s*;\s*', ';'),
        (r'\s*\.\s*', '.'),
    ]

    for pattern, replacement in punctuation:
        normalized = re.sub(pattern, replacement, normalized)

    normalized = re.sub(r'\s+!', '!', normalized)

    arrows = [
        (r'\s*=>\s*', '=>'),
        (r'\s*->\s*', '->'),
        (r'\s*<-\s*', '<-'),
        (r'\s*\|\-\s*', '|-'),
    ]

    for pattern, replacement in arrows:
        normalized = re.sub(pattern, replacement, normalized)

    math_ops = [
        (r'\s*\*\s*', '*'),
        (r'\s*\+\s*', '+'),
        (r'\s*-\s*', '-'),
        (r'\s*/\s*', '/'),
        (r'\s*\^\s*', '^'),
    ]

    for pattern, replacement in math_ops:
        normalized = re.sub(pattern, replacement, normalized)

    normalized = re.sub(r'\s+', ' ', normalized)

    return normalized.strip()

def check_theorem_signature_match(theorem1: str, theorem2: str) -> bool:


    sig1 = extract_theorem_signature(theorem1)
    sig2 = extract_theorem_signature(theorem2)

    if sig1 is None or sig2 is None:
        return False

    norm_sig1 = normalize_signature(sig1)
    norm_sig2 = normalize_signature(sig2)

    logger.info("SIGNATURE ONE: %s", norm_sig1)
    logger.info("SIGNATURE TWO: %s", norm_sig2)

    return norm_sig1 == norm_sig2

def _remove_comments(text: str) -> str:


    result = ""
    i = 0
    while i < len(text):

        if i < len(text) - 1 and text[i:i+2] == '/-':

            end_pos = text.find('-/', i + 2)
            if end_pos != -1:

                i = end_pos + 2
                continue
            else:

                break
        else:
            result += text[i]
            i += 1

    lines = result.split('\n')
    cleaned_lines = []

    for line in lines:
        if '--' in line:

            comment_pos = line.find('--')
            if comment_pos != -1:
                line = line[:comment_pos].rstrip()

        cleaned_lines.append(line)

    return '\n'.join(cleaned_lines)

def remove_import_statements(text: str) -> str:
    return _remove_all_nontheorem_lines(text)

def remove_import_lines(text: str) -> str:
    lines = text.split("\n")
    new_lines = []
    for line in lines:
        if line.startswith("import"):
            continue
        if line.startswith("open"):
            continue
        if line.startswith("set_option"):
            continue
        new_lines.append(line)

    return "\n".join(new_lines)

def extract_missing_identifiers(error_message: str) -> List[str]:

    if not error_message:
        return []

    identifiers = []

    unknown_constant_pattern = r"unknown constant\s+'([^']+)'"
    matches = re.findall(unknown_constant_pattern, error_message, re.IGNORECASE)
    identifiers.extend(matches)

    unknown_identifier_pattern = r"unknown identifier\s+'([^']+)'"
    matches = re.findall(unknown_identifier_pattern, error_message, re.IGNORECASE)
    identifiers.extend(matches)

    return identifiers

def _check_for_sorries(proof: str):

    no_imports_proof = remove_import_statements(proof)
    no_comments_proof = _remove_comments(no_imports_proof)

    if re.search(r'\b(sorry|admit)\b',  no_comments_proof, re.IGNORECASE):
        return True
    else:
        return False

def _extract_all_theorems_from_string(text: str) -> List[str]:

    if not text or not text.strip():
        return []
    text_no_imports = remove_import_statements(text)
    text_no_comments = _remove_comments(text_no_imports)
    match_iterator = re.finditer(r'\btheorem\b', text_no_comments)

    positions = [match.start() for match in match_iterator] + [len(text_no_comments)]

    theorems = []

    for idx, position in enumerate(positions[:-1]):
        extracted_theorem = text_no_comments[position:positions[idx+1]]
        extracted_theorem = extracted_theorem.strip()
        theorems.append(extracted_theorem)
    return theorems
