"""Build the growing-period manuscript from its repository or source archive."""

import os
from pathlib import Path
import re
import shutil
import subprocess


def main():
    root = Path(__file__).resolve().parents[1]
    stem = "growing-period-dirichlet-values"
    source = Path("paper") / f"{stem}.tex"
    if not (root / source).is_file():
        source = Path(f"{stem}.tex")
    build = root / "build" / "latex"
    build.mkdir(parents=True, exist_ok=True)

    # Fix metadata dates and omit the directory-dependent PDF trailer ID.
    env = dict(os.environ, SOURCE_DATE_EPOCH="1795003200", FORCE_SOURCE_DATE="1", TZ="UTC")
    command = [
        "pdflatex", "-no-shell-escape", "-interaction=nonstopmode", "-halt-on-error",
        "-file-line-error", f"-jobname={stem}", "-output-directory=build/latex",
        # This paper has no EPS figures requiring an external converter.
        r"\def\DoNotLoadEpstopdf{}\pdftrailerid{}\input{" + source.as_posix() + "}",
    ]
    for pass_number in range(1, 4):
        result = subprocess.run(command, cwd=root, env=env, stdout=subprocess.PIPE,
                                stderr=subprocess.STDOUT)
        transcript = build / f"pass-{pass_number}.txt"
        transcript.write_bytes(result.stdout)
        if result.returncode:
            raise SystemExit(f"pdfLaTeX failed on pass {pass_number}. See {transcript}")

    log = (build / f"{stem}.log").read_text(errors="replace")
    issues = re.findall(r"^.*(?:LaTeX Warning:|Package \S+ Warning:|Overfull \\[hv]box|"
                        r"Underfull \\[hv]box|Rerun to get).*$", log, re.MULTILINE)
    if issues:
        raise SystemExit("\n".join(issues))

    output = root / "output" / "pdf" / f"{stem}.pdf"
    output.parent.mkdir(parents=True, exist_ok=True)
    shutil.copyfile(build / f"{stem}.pdf", output)
    print(output.relative_to(root))


if __name__ == "__main__":
    main()
