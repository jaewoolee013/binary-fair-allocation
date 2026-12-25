"""Check the tables and numerical examples printed in Paper.md (Python 3.10+).
Purely supplementary. The Lean proofs do not depend on this script.
"""
from itertools import product
from pathlib import Path
from collections import defaultdict


def require(ok, what):
    if not ok:
        raise ValueError(what)


paper = Path(__file__).with_name("Paper.md").read_text(encoding="utf-8")
tables = [[list(map(str.strip, line[1:-1].split("|"))) for line in block.splitlines()[2:]]
          for block in paper.split("\n\n") if block.startswith("| ")]
require(len(tables) == 4, "Unexpected manuscript structure")
states = {(int(h), int(s)): (who, head) for h, s, who, head in tables[0]}
require(len(states) == 4, "Incomplete queue")


def queue(a, b, n, mode="queue"):
    # A is 0 and B is 1. The first good is the lowest bit.
    front = 0
    result = []
    for i in range(n):
        flags = ((a >> i) & 1, (b >> i) & 1)
        h, s = flags[front], flags[1 - front]
        winner, head = states[h, s]
        require((winner, head) == (("H", "S") if h else ("S", "H")), "Queue table")
        recipient = front if winner == "H" else 1 - front
        if not (h or s) and mode != "queue":
            recipient = None if mode == "discard" else 0
        result.append(recipient)
        if head == "S":
            front = 1 - front
    return result


def bundle(xs, agent):
    return sum(1 << i for i, p in enumerate(xs) if p == agent)


def check(n, f, neutral=False):
    end = (1 << n) - 1
    types = range(end + 1)
    table = {(a, b): f(a, b) for a, b in product(types, repeat=2)}
    values = defaultdict(set)
    for (a, b), x in table.items():
        y = end ^ x
        require(x in types, "Full allocation")
        u, v = (a & x).bit_count(), (b & y).bit_count()
        require(u + v == (a | b).bit_count(), "Welfare")
        require(u + 1 >= (a & y).bit_count() and v + 1 >= (b & x).bit_count(), "EF1")
        values[a.bit_count(), b.bit_count(), (a & b).bit_count()].add((u, v))
        for t in types:
            require((a & table[t, b]).bit_count() <= u, "SP for A")
            require((b & (end ^ table[a, t])).bit_count() <= v, "SP for B")
    if neutral:
        require(all(len(scores) == 1 for scores in values.values()), "Neutrality")


def count_rule(a, b, n):
    x = 0
    for i in range(n):
        g = 1 << i
        p, q = (a & (2 * g - 1)).bit_count(), (b >> i).bit_count()
        if (a & g and (not b & g or p <= q)) or (not (a | b) & g and p > q):
            x |= g
    return x


if __name__ == "__main__":
    for row, mode in zip(tables[1], ["discard", "fixed", "queue"], strict=True):
        for index, a in [(1, 3), (2, 2)]:
            xs = queue(a, 2, 2, mode)
            names = ", ".join({None: "Unassigned", 0: "A", 1: "B"}[p] for p in xs)
            require(row[index] == f"{names} ({xs.count(0)})", "Two-good example")
    witness = [list(map(int, row[1:])) for row in tables[2]]
    require(len(witness) == 8 and all(len(row) == 8 for row in witness), "Witness size")
    check(3, lambda a, b: witness[a][b], neutral=True)
    require(bundle(queue(3, 7, 3), 0) == 1 and count_rule(3, 7, 3) == 3,
            "Difference between constructions")
    for length in range(7):
        check(length, lambda a, b: bundle(queue(a, b, length), 0))
        check(length, lambda a, b: count_rule(a, b, length))
    print("PASS: queue table, two-good example, neutral witness, both rules through six goods")
