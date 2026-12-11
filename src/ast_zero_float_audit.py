#!/usr/bin/env python3
"""AST zero-float audit enforcing 0 float literals, 0 float casts, and 0 float-only imports across src/ and tests/."""
from __future__ import annotations

import ast
import pathlib
import sys

FORBIDDEN_IMPORTS = {"numpy", "scipy", "math", "cmath", "matplotlib", "torch", "jax"}
FORBIDDEN_CALLS = {"float", "complex"}


def audit_file(path: pathlib.Path) -> list[str]:
    errors: list[str] = []
    tree = ast.parse(path.read_text(encoding="utf-8"), filename=str(path))
    for node in ast.walk(tree):
        if isinstance(node, ast.Constant) and isinstance(node.value, (float, complex)):
            errors.append(f"{path}:{node.lineno}: forbidden float/complex literal {node.value!r}")
        elif isinstance(node, ast.Import):
            for alias in node.names:
                root = alias.name.split(".")[0]
                if root in FORBIDDEN_IMPORTS:
                    errors.append(f"{path}:{node.lineno}: forbidden floating-point import {alias.name!r}")
        elif isinstance(node, ast.ImportFrom):
            if node.module:
                root = node.module.split(".")[0]
                if root in FORBIDDEN_IMPORTS:
                    errors.append(f"{path}:{node.lineno}: forbidden floating-point import from {node.module!r}")
        elif isinstance(node, ast.Call):
            if isinstance(node.func, ast.Name) and node.func.id in FORBIDDEN_CALLS:
                errors.append(f"{path}:{node.lineno}: forbidden call {node.func.id}()")
            elif isinstance(node.func, ast.Attribute) and node.func.attr in {"evalf", "n"}:
                errors.append(f"{path}:{node.lineno}: forbidden floating evaluation .{node.func.attr}()")
    return errors


def main() -> int:
    repo_root = pathlib.Path(__file__).resolve().parent.parent
    targets = sorted((repo_root / "src").glob("*.py")) + sorted((repo_root / "tests").glob("*.py"))
    all_errors: list[str] = []
    for path in targets:
        all_errors.extend(audit_file(path))
    if all_errors:
        for err in all_errors:
            print("FAIL:", err)
        return 1
    print(f"AST ZERO-FLOAT AUDIT PASSED ({len(targets)} files checked, 0 violations).")
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
