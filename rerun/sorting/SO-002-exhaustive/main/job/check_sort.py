"""Check a merge sort on every small array. Each element has a key and its original position."""

import itertools
import json
import sys

from merge_sort import merge_sort

options = dict(item.removeprefix("--").split("=") for item in sys.argv[1:])
length, keys, cases = int(options["length"]), int(options["keys"]), 0


def report(**values):
    print("BADSTATE " + json.dumps({"strength": "bounded", "cases": cases, **values}))
    sys.exit(0)


for size in range(length + 1):
    for values in itertools.product(range(keys), repeat=size):
        cases += 1
        items = [(value, position) for position, value in enumerate(values)]
        output = merge_sort(items, key=lambda item: item[0], variant=options["variant"])
        # Python compares pairs, so this one list is in order, complete, and stable.
        expected = sorted(items)
        if output != expected:
            report(
                verdict="refuted",
                summary=f"The array {list(values)} gives a wrong result.",
                counterexample={"input": list(values), "output": output, "expected": expected},
            )
report(verdict="holds", summary=f"All {cases} arrays sort correctly and stay stable.")
