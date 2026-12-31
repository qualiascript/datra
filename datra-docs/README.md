# Datra documentation

This folder builds the Datra primer, preprint and topology companion PDFs.

## Primer

From this folder, build the primer PDF with:

```sh
make primer
```

This writes `../primer.pdf`.

## Preprint

```sh
make preprint
```

This writes `../preprint.pdf`.

## Companion paper

Run `make topology` to build [the companion PDF](../topology.pdf) from
[topology.tex](topology.tex). The paper characterizes when dependent argument
assignments glue uniquely, explains how matched `{}` calls forget presentation
order by sheafification, constructs finite folio sums as atlas merges and
recovers the horizontal sum from two singleton blocks. Section 14 compares
the results with the [archived April paper](../old/datra_maps.md).

The [DatraTopology module](../datra-lean/DatraTopology.lean) imports the preprint
semantics and executable singleton certificates. Check it from the repository root with
`lake build DatraTopology`.
