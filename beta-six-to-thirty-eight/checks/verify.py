"""Replay the determinant and single-form certificates from the distributed inputs."""
import gzip
import json
from fractions import Fraction
from pathlib import Path
import shutil
import subprocess
import sys
from tempfile import TemporaryDirectory

import certify_arithmetic
import check_seed

HERE = Path(__file__).resolve().parent


def read_json(path):
    return json.loads(path.read_text())


def run(script, *args, cwd=HERE, capture=False):
    return subprocess.run([sys.executable, "-B", str(HERE / script), *args], cwd=cwd,
                          check=True, text=True, stdout=subprocess.PIPE if capture else None)


def main():
    margin = read_json(HERE / "profile38-margin.json")
    seeds = read_json(HERE / "seed-certificates.json")
    expected = next(s for s in seeds if (s["h"], s["q"]) == (4, 34))
    matrix = check_seed.seed(34, 4)
    assert [[str(cell) for cell in row] for row in matrix] == expected["matrix"]
    for rec in expected["rank_checks"]:
        rank, columns, residue = check_seed.mod_rank_pivots(matrix, rec["prime"])
        assert (rank, columns, residue) == (18, rec["columns"], rec["minor_mod_p"])
    run("check_seed_and_bounds.py")
    run("independent_determinant_seed.py")
    run("check_residues.py")

    profile = HERE / "profile38.json"
    cells = HERE / "profile38-arith-r4.json.gz"
    calculated = certify_arithmetic.run(profile, verify=cells)
    stored = json.loads(gzip.decompress(cells.read_bytes()))
    for field in ("main", "G", "small_prime_charge", "odd_lower_bound", "number_cells"):
        assert calculated[field] == stored[field], field
    assert Fraction(calculated["odd_lower_bound"]) == Fraction(margin["odd_lower"])

    with TemporaryDirectory() as tmp:
        work = Path(tmp)
        proposal = "profile38-envelope.json"
        shutil.copyfile(profile, work / profile.name)
        shutil.copyfile(HERE / proposal, work / proposal)
        run("certify_analytic.py", profile.name, proposal, cwd=work)
        name = "profile38-analytic-certified.json"
        result, reference = read_json(work / name), read_json(HERE / name)
        assert result["profile"] == reference["profile"]
        assert len(result["knots"]) == len(reference["knots"]) == 25
        for actual, saved in zip(result["knots"], reference["knots"]):
            assert actual["s"] == saved["s"]
            assert Fraction(actual["upper"]) <= Fraction(saved["upper"])
        assert Fraction(result["analytic_upper"]) <= Fraction(margin["analytic_upper"])
        print("All 25 contour upper bounds and the integrated bound verified.", flush=True)

    single = json.loads(run("single_form_certificate.py", capture=True).stdout)
    reference = read_json(HERE / "single-form-check.json")
    assert single == reference
    assert Fraction(single["cleared_upper"]) < Fraction(-525, 10000)
    print("Single-form denominator, phase, both nonzero residues and decay bound verified.")


if __name__ == "__main__":
    main()
