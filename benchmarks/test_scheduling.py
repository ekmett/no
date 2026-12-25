"""Checks for the opt-in scheduling workload, independent of either solver."""

import unittest

import scheduling


class Scheduling(unittest.TestCase):
    def test_plans(self):
        # Greedy assignment to worker 1 blocks a later job.
        work = [[2, 3, 3], [3, 4, 3]]
        self.assertTrue(scheduling.feasible(work))
        self.assertTrue(scheduling.valid(work, [2, 1]))
        self.assertFalse(scheduling.valid(work, [1, 2]))
        self.assertFalse(scheduling.valid(work, [2]))
        self.assertFalse(scheduling.valid(work, [2, 0]))
        self.assertFalse(scheduling.feasible([[2, 5, 2], [3, 4, 3]]))

    def test_ties_and_limits(self):
        case = scheduling.schedule("", [[2, 2, 2]])
        for worker in (1, 2):
            self.assertTrue(case.validate(f"assign [[2, 2, 2]] 0 0 [{worker}]"))
        self.assertFalse(case.validate("no_answer"))
        failed = scheduling.cases()["late20"]
        self.assertTrue(failed.validate("no_answer"))
        for message in ("budget_exhausted", "unresolved", ""):
            self.assertFalse(failed.validate(message))


if __name__ == "__main__":
    unittest.main()
