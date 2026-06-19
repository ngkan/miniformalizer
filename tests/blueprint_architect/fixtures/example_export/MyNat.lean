module

import Architect

public section

@[blueprint (statement :=                        )]
inductive MyNat : Type where
  | zero : MyNat
  | succ : MyNat → MyNat

namespace MyNat

@[blueprint

  "def:nat-add"
  (statement :=                                )]
def add (a b : MyNat) : MyNat :=
  match b with
  | zero => a
  | succ b => succ (add a b)

@[simp, blueprint
  (statement :=                                                                                 )]
theorem zero_add (a : MyNat) : add zero a = a := by

  induction a <;> simp [*, add]

@[blueprint
  (statement :=                                                                    )]
theorem succ_add (a b : MyNat) : add (succ a) b = succ (add a b) := by

  sorry

@[blueprint
  (statement :=                                                        )]
theorem add_comm (a b : MyNat) : add a b = add b a := by
  induction b with
  | zero =>
    have := trivial

    simp [add]
  | succ b ih =>

    sorry_using [succ_add]

@[blueprint
  (uses := [add])
  (statement :=                                      )]
def mul (a b : MyNat) : MyNat := sorry

@[blueprint
  (statement :=                                                        )]
theorem mul_comm (a b : MyNat) : mul a b = mul b a := by sorry

@[blueprint "thm:flt"
  (statement :=                              )
  (title := "Taylor-Wiles")

  (uses := [mul])

  (proof :=                                               ) (proofUses := [mul_comm])
  (notReady := true) (discussion := 1)]
theorem flt : (sorry : Prop) := sorry

end MyNat
