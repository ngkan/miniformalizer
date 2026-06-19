from __future__ import annotations

class SharedBudget:


    def __init__(self, total: int) -> None:
        self._left = total
        self.total = total

    def take(self) -> bool:

        if self._left <= 0:
            return False
        self._left -= 1
        return True

    @property
    def remaining(self) -> int:

        return max(0, self._left)

    @property
    def used(self) -> int:

        return self.total - self.remaining
