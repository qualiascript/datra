# Reading Datra's atlases

Three districts have three candidates each. How many choices does the country
have? For one national seat, there are nine. For a delegation with one seat
per district, there are twenty-seven. Both answers come from the same register.
What changes is the shape of the selection. In Datra, you can express that
difference by changing the source of a transformation into the same atlas.

This guide follows the [primer](../../primer.pdf) and the twelve sections of
the [preprint](../../preprint.pdf). The district names are illustrative.
The brackets and assignments in the census example use the primer's
mathematical notation. The [joint survey in Datra](#the-joint-survey-in-datra)
shows how to move a lookup in a running program.

## From a register to an atlas

*Preprint §§1–6 · Dominions, insertions, chains, consolidations, folios and atlases*

Here are the candidate registers from the primer, with a district name for
each set.

| District | Symbol | Candidate IDs |
| --- | --- | --- |
| Alder | A | 1, 4, 7 |
| Brine | B | 2, 3, 5 |
| Copper | C | 6, 8, 9 |

Each register is a **dominion**, a finite or countably infinite set. An
ordinary function can send several candidates to the same polling station.
Registering each candidate in a national census requires a stronger guarantee.
Distinct candidates must retain distinct identities. Datra calls such an
injective function a **domanial insertion**.

Suppose Brine and Copper share an eastern administration. The census office
publishes three pages at increasing levels of detail.

![Three maps beside a register tree. Brine and Copper join to form East on page 1. East and Alder join at the national root on page 0.](figures/atlas-pages.svg)

*Figure 1. Read from the bottom up to see more detail. Follow the arrows
down to trace an entry from its district to the national register.*

The coastline stays fixed. The border between Brine and Copper disappears
on page 1, where both districts report to East. Alder keeps the same
register on pages 2 and 1. The map illustrates the grouping. The order of
the districts comes from the positions in the tree.

- A **chain** orders the positions on one page. Datra permits well-orders
  below ω<sup>ω</sup>, so an entire infinite sequence of positions can
  precede another.
- A **consolidation** sends each detailed position to its parent, in order,
  and reaches every parent. Brine and Copper can form East because they are
  consecutive. Grouping Alder and Copper around Brine would require changing
  the order first.
- A **folio** stores a finite, nonempty sequence of pages beginning with one
  position. Its **spine** lets you ask for any page number. Beyond the last
  stored page you see the final page again. This lets two surveys of different
  depths be read together.
- A **pagination** includes the folio and the relationships between its page
  positions. Alder on page 1 and Alder on page 2 are distinct positions even
  when their registers agree.

Attach the registers and their insertions to this pagination and you have
an **atlas**. Different positions on the same page must have disjoint images
in the national register. A candidate may appear on several pages along the
same branch, but two districts on one page cannot claim the same national entry.

The **extent** is the register at the root. The **territory** is the ordered
family of registers on the final page. Each of those registers is a **region**.
The **cardinality** of this atlas is three, the number of stored pages.
Looking up page 12 reuses page 2 and leaves the cardinality unchanged.

The atlas above presents `[A; [B; C]]`. Another office could publish
`[[A; B]; C]` using the same nine candidates. A program looking for the
two districts under East can tell the presentations apart. Regrouping
preserves the candidates while changing how the program reaches them.

## What must survive a change of atlas?

*Preprint §7 · Transposals and transversals*

Suppose a new census renumbers local and national entries. Start with
Brine's entry for candidate 3. There are two ways to find the new national ID.

1. Look up the old national ID, then translate it to the new register.
2. Translate the local entry, then look it up in the new national register.

![The old Brine entry 3 goes through national ID 3 or new local entry 23. Both routes end at national ID 103.](figures/commuting-square.svg)

*Figure 2. Translate first or look up first. Both routes must lead to
national ID 103.*

An **atlas morphism** sends positions to positions, respects their links
to ancestors, and injects each register into its destination register.
The two routes must agree for every inclusion. This is the commuting
square in the preprint.

Datra names four successively stronger guarantees.

| Kind of morphism | Additional guarantee |
| --- | --- |
| Transposal | Distinct source positions have distinct destinations. |
| Ordered transposal | Positions ordered left to right remain in that order, comparing at a common level when necessary. |
| Transversal | Every entry traceable to a final region stays traceable at its destination. |
| Stable transversal | The root goes to the root. |

For example, sending both Brine and Copper to East collapses two positions,
even if all six candidates keep distinct IDs. That fails the transposal
test. Swapping the two districts keeps them distinct but fails the order test.

## Coverage and totality answer different questions

*Preprint §§8–9 · Maps, cartography and coalitions*

**Does the detailed survey account for everyone?** An entry is **covered**
if its national identity can be traced to a final region. An **atlas map**
covers its entire extent. Our original nine-candidate atlas is a map.

**Has every seat been decided?** A **total atlas map** has exactly one
entry in each final region. Our original map still leaves three choices per
seat. Each selection below narrows the registers, including the extent of
the resulting selection.

| Selection | Entries in its extent | Possible delegations |
| --- | ---: | ---: |
| `[A; [B; C]]` | 9 | 27 |
| `[A := 7; [B; C]]` | 7 | 9 |
| `[A := 7; [B := 2; C]]` | 5 | 3 |
| `[A := 7; [B := 2; C := 6]]` | 3 | 1 |

The last row is a total map. Its three selected entries embed into the
original atlas in their respective positions. We can now answer the opening
question using two kinds of stable transversal into the original atlas.

- For a **national seat**, start with a one-page atlas containing one
  entry. Its root must go to the national root. There are 3 + 3 + 3 = 9
  possible images for the entry.
- For a **delegation**, start with the same pagination as the country and
  one entry per district. Keep each position fixed. The three independent
  choices give 3 × 3 × 3 = 27 ways to embed the delegation.

![Two maps of the same nine candidates. The national map selects 7. The district map selects 7 in Alder, 2 in Brine and 6 in Copper.](figures/selection.svg)

*Figure 3. Each double ring marks one selection. With a national seat,
choosing 7 finishes the job. With district seats, it still leaves nine
possible pairs for Brine and Copper.*

Now remove candidate 9 from Copper's register but leave the national and
East registers unchanged. This atlas fails coverage. Two operations let
us ask different questions about it.

- **Charter** keeps the page structure and restricts each register to covered
  entries. This removes 9 from both East and the national register. The
  resulting map has eight candidates. Every transversal from a
  map into the original atlas factors uniquely through this charted map.
- **Coalization** takes the extent of that charted map. We get the eight
  covered candidates together, without the district hierarchy. For a
  one-page register, giving a stable transversal into the original atlas
  amounts to giving an insertion into this coalition.

![Before charting, ID 9 appears in East and the national register but in no district. After charting, the same tree contains only IDs 1 through 8.](figures/coverage.svg)

*Figure 4. Compare the trees from the top down. The districts agree
exactly. The first difference appears in East, where the underlined 9
has no district entry feeding into it.*

These two correspondence rules are the adjunctions in §§8–9. Neither
operation can infer which district should have registered candidate 9.

In the interpreter, [inhabitation](../src/DatraTypes/Evaluation/Inhabitation.hs)
tracks evidence about the number of possible values.
[Slot completion](../src/DatraTypes/Evaluation/Overload.hs) can use a unique
inhabitant when a slot lacks both a supplied value and a default. Knowing
that *some* candidate exists would be insufficient to fill the seat.

## Combining registers while keeping their origins

*Preprint §10 · Atlas confederations*

Suppose two countries both issue local ID 7. A joint register can keep
`(left, 7)` and `(right, 7)` distinct. An **atlas merge** forms this disjoint
union at the new root, then places the two countries' pages side by side,
starting with their original roots on page 1.

![Two identical one-entry registers each contain 7. Their joint register has two distinct entries, (left, 7) and (right, 7).](figures/merge.svg)

*Figure 5. The joint register records which country issued each 7.
Looking at the two original registers alone cannot tell them apart.*

A **confederation** retains the tagged member atlases, how they were
merged, and the resulting atlas. A morphism between confederations sends
each source tag to a target tag and supplies a stable transversal between
the corresponding atlases.

A **federation** requires something further. Each pair of members must be
distinguishable on some page, either by the order type of its positions
or by disjoint registers at a corresponding position. The two one-page
atlases in Figure 5 fail this test. Both have one position holding `{7}`,
and repeating that page never reveals a difference.

The **horizontal sum** combines confederations and acts on their
transformations component by component. Its **braider** swaps the two
sides, its **associator** changes the grouping of three sides, and its
**unitors** remove an empty side. These are explicit, reversible changes of
presentation. A consumer can still distinguish the original layouts.

## From individual atlases to systems of reports

*Preprint §§11–12 · Data transformations and stable confederal data*

Think of a report that assigns a polling station to every candidate in an
atlas. Given a translation from atlas X to atlas Y, we can read a report
on Y for each candidate in X by looking up that candidate's image in Y.
The translation goes from X to Y, while the report travels from Y back to X.

![The delegation embeds into the country from left to right. The national report restricts from right to left, retaining the polling stations for 7, 2 and 6.](figures/report-restriction.svg)

*Figure 6. Read the top arrow first, then the bottom one. The inclusion
tells us which national entries to look up. The restricted report gives
the delegates their original polling stations.*

A **presheaf** assigns a set of possible reports to each atlas and supplies
these backward operations. The identity translation leaves a report unchanged.
Restricting a report in two steps gives the same answer as restricting it
along the composite translation. The preprint calls the category of these
presheaves **DaTra**. A morphism between two such systems converts reports
in a way that commutes with restriction. For example, replace each polling
station with its street address. Whether we do this before or after selecting
the three delegates, we get the same three addresses. The transversal and
stable transversal variants of DaTra limit which translations the reports
must respect.

One particularly useful system of reports comes from a fixed atlas A.
At X, its reports are all atlas morphisms from X to A. This is the
**Yoneda representation** of A.

- A **navigation** embeds such a system into a DaTra object without
  identifying distinct reports at any X.
- An **expedition** is a navigation whose representing atlas is a map.
- A **data transformation map** is a DaTra object for which every navigation
  is an expedition. An **atlas map federation** satisfies this test after
  passing from the federation to its associated DaTra object.

### Day convolution and the joint survey

**Stable confederal data** assigns reports to confederations, using stable
transversals on their components. Suppose two offices contribute to one
survey. The election office tells us where Brine's candidates vote. The
transport office tells us which bus Copper's candidates take.

The election office has the national report from Figure 6. Who should
look up Brine's entries?

![Two ways to survey Brine and Copper. The survey can look up Brine in the national report, or the election office can supply just Brine’s rows. Both use the same Copper bus report.](figures/day-convolution.svg)

*Figure 7. Each column describes the whole survey. The ⊞ places the two
sources side by side. The orange arrow moves the lookup from the survey
to the election office.*

- **Left column.** The office sends the national report. The survey uses
  Brine's inclusion in the country to look up IDs 2, 3 and 5.
- **Right column.** The office uses that same inclusion to restrict its
  report before sending it. The survey can now use Brine's report directly.

Either way, Brine's three candidates vote at the school, and Copper's
three candidates take the Harbor bus. **Day convolution counts these as
one joint report.** What matters is that the very same inclusion connects
the two descriptions. Matching answers alone would prove too little.

In general, a description consists of two reports and an arrow from the
survey into the horizontal sum of their two confederations. Figure 7 shows
the basic rule for comparing descriptions. If the survey arrow ends with
a translation on one component, we can remove that step and restrict
that component's report along the translation instead, just as in Figure 6.
The other report stays fixed. All descriptions connected by a
sequence of these moves, in either direction, represent one element of
the Day convolution.

This extends horizontal sum from concrete confederations to whole reporting
systems. The system represented by the empty confederation serves as the
unit. Together with the coherent swaps and regroupings, this gives the
symmetric monoidal category `StaConfDaMon`.

### The joint survey in Datra

Follow the word `brine` through the two versions of Figure 7. Every
candidate in a district uses the same polling station in this example,
so one field per district suffices. The bus route comes from Copper.

```datra
Datra@(do
  stations := (alder := "Library"; brine := "School"; copper := "Town hall")
  bus := "Harbor bus"

  full := (polls := stations; route := bus)
  local := (polls := stations.brine; route := bus)

  left := "%(full.polls.brine) / %(full.route)"
  right := "%(local.polls) / %(local.route)"
  yield "%(left) | %(right)")
```

In `full`, the `polls` field holds the whole national register. The reader
selects `.brine` **after** the two reports have been paired. In `local`,
the producer selects `.brine` **before** pairing the reports. The reader
can use `local.polls` directly. The `route` field never changes.

Save the block as `survey.datra`. With the [runtime image built from this
checkout](../README.md#build-the-images-from-source), run it using the
core language alone. The `%(…)` expressions insert values into the output
string.

```sh
docker run --rm -i datra-haskell:prod build --no-std \
  --input - --ast-output /dev/null --output - < survey.datra
```

```text
"School / Harbor bus | School / Harbor bus"
```

Try changing `"School"` to `"Gym"`. Both answers change together. Then
change only `stations.brine` to `stations.alder`. The right answer now
says `Library`. That change selects a different district instead of moving
the same lookup.

The two inputs still have different shapes. A reader of `full` could also
ask for Alder. A reader of `local` has only Brine's station. The equivalence
is about **this survey** and the restriction it uses.

## Reading the implementation

The Haskell model of the [sequential operator](../src/DatraTypes/MapOperators/SequentialOperator.hs)
(`;`) builds on horizontal sum and flattens nested sequences in order.
Each [`HorizontalSumValue`](../src/DatraCore/DataTransformations/StableConfederalData/HorizontalSum/Internal.hs)
stores the two sources, the survey arrow and both reports. Haskell still
exposes these individual descriptions. The [formal model](../../datra-lean/Semantics.lean)
identifies descriptions related by the restriction rule in Figure 7.
The program above spells out both lookups so you can compare the results
without relying on an automatic rewrite.

The corresponding Haskell interfaces include
[AtlasMap](../src/DatraCore/Atlases/Derived/Cartography/AtlasMap/AtlasMap.hs),
[Charter](../src/DatraCore/Atlases/Derived/Cartography/Charter/Charter.hs),
[AtlasFederation](../src/DatraCore/Atlases/Derived/AtlasConfederations/AtlasFederation/AtlasFederation.hs),
[Navigation](../src/DatraCore/DataTransformations/DataTransformationMaps/Navigation/Navigation.hs)
and [HorizontalSum](../src/DatraCore/DataTransformations/StableConfederalData/HorizontalSum/HorizontalSum.hs).
