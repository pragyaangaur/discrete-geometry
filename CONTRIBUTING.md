# Contributing to Discrete Geometry

Choose an [entry](PROBLEMS.md) or propose a new problem. Search the issue tracker for its ID before opening a discussion. A source correction, a partial bound or a failed reproducible experiment can be useful.

1. Give the statement with its quantifiers, parameters, definitions and equivalence relation. Include source pages, relevant literature, dates checked and prior attempts. Label an unverified source claim explicitly.
2. Use the existing ID in your title. For a new entry, suggest a descriptive title and let the maintainer assign a permanent ID. Explain overlaps. Keep earlier IDs and links intact.
3. Submit a small pull request with the argument or data, credit, a reproduction command and expected output. Identify AI assistance, tools used and what you checked personally. Share only materials you have permission to distribute.
4. Update [the register](QUESTIONS.md) and [JSON](questions.json) together. Run `python3 scripts/catalogue.py`, then `python3 scripts/catalogue.py --check`. Include the generated PROBLEMS.md. For mathematics, follow the [Lean](lean/README.md) or [experiment](EXPERIMENTS.md) instructions as applicable.

## Review and credit

Pragyaan Gaur maintains the project. Review starts with provenance and statement fidelity, then checks the argument, formalization or computational evidence. Record assumptions and remaining gaps. Catalogue checks cover links and IDs. Independent mathematical review and priority checks are separate. Keep earlier results linked when improving a bound.

Contributors retain credit for their work and may publish their own papers, including on Hexagon. List authors and preferred citation in the contribution. A merge does not confer authorship on the maintainer or authorize submission on your behalf.
