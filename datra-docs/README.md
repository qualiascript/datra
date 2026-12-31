# Datra documentation

This folder builds the Datra primer and preprint PDFs.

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

The [base change companion](base-change-outline.md) characterizes when local
dependent argument assignments glue uniquely and relates descent to total
atlas maps, prime folio sums and diagonal traversal. It includes a comparison
with the [archived April paper](../old/datra_maps.md).
The [DatraTopology module](../datra-lean/DatraTopology.lean) imports the preprint
semantics and executable singleton certificates. Check it from the repository root with
`lake build DatraTopology`.
