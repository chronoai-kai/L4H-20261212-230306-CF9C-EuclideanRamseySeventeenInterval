# Exact gap bounds for the seventeen-term proof

## Original statement

Three specified rational gaps have the stated exact values and certify a gap of at most nine throughout $[7/16,179/400]$ for the period thirty-seven.

## Source or original work

Hei Chun Leung and Chi Hoi Yip, Avoiding short progressions in Euclidean Ramsey theory II, first arXiv edition.

## Definitions and assumptions

Dimensions, lengths, coefficients and range restrictions are quantified explicitly in the proposition.

[Portal preparation and Lean input](lean/preparation/portal-publication/README.md)

## Original paper

Avoiding short progressions in Euclidean Ramsey theory II

https://arxiv.org/pdf/2611.12360v1

File SHA-256: e132d466194de66f21b5642b1f19cb9f973e17471f07397ac90f4e40caab0e90

Section 3.1, equations 15 and 16, page 6

Use the coloring ( 5 ) with $p=37$ and $s=9$. By Lemma 2.2, the coloring contains no red three-term progression with squared spacing $R\in[9,19/2]\pmod{37/2}$. We first show that it contains no blue $17$ -term progression with squared spacing $U\in J\pmod{37/2}$, where $J=\left[\frac{7}{16},\frac{179}{400}\right].$ Indeed, exact evaluation by Lemma 2.4 gives (16) $\displaystyle G_{37,17}\left(\frac{11}{25}\right)$ $\displaystyle=\frac{221}{25},$ $\displaystyle G_{37,17}\left(\frac{111}{250}\right)$ $\displaystyle=\frac{222}{25},$ $\displaystyle G_{37,17}\left(\frac{67}{150}\right)$ $\displaystyle=\frac{134}{15}.$ Since the Lipschitz constant in Lemma 2.3 is $64$ when $M=17$, we have $G_{37,17}(U)\leq 9$ whenever at least one of the following holds: $\left|U-\frac{11}{25}\right|\leq\frac{1}{400},\qquad\left|U-\frac{111}{250}\right|\leq\frac{3}{1600},\qquad\left|U-\frac{67}{150}\right|\leq\frac{1}{960}.$ The corresponding intervals overlap consecutively, and their union contains $J$. This proves the claim by Lemma 2.2 and ( 9 ).
