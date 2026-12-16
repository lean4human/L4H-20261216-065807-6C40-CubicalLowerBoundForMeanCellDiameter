# Cubical lower bound for the largest mean cell diameter

## Original statement

For $d\ge1$ and $n\ge2d$, the maximum mean diameter satisfies $\Delta(d,n)\ge d\binom{n-d}{d}/\binom{n-1}{d}$.

## Source or original work

Antoine Deza and Feng Xie, Hyperplane Arrangements with Large Average Diameter, Proposition 8.

## Definitions and assumptions

In real affine space take nonzero normals. Every choice of $d$ hyperplanes meets at a unique point and no $d+1$ meet. Count closures of bounded components of the complement. Cell diameter counts edges on a shortest path, maximized over pairs of vertices. Give all bounded cells equal weight. Maximize over all such arrangements with the given plane count and dimension.

[Portal preparation and Lean input](lean/preparation/portal-publication/README.md)

## Original paper

Average diameter of a bounded cell of a simple arrangement

https://web.archive.org/web/20250119044246id_/http://www.openproblemgarden.org/op/average_diameter_of_a_bounded_cell_of_a_simple_arrangement

File SHA-256: 72553b489dae6bf60f4d195cde82d6c282901f572de1059341e166df2a0b92ea

Open Problem Garden, node 605, Discussion, cubical lower bound

$ \Delta_{{\mathcal A}}(d,n)\geq d{n-d \choose d}/{n-1 \choose d} $ for $ n\geq 2d $.
