# Minimum overlap with an odd density parameter

Supplement to Theorem 5, version 2, 21 December 2026. Mathematical argument awaiting independent review. This concerns marked graphs. The examples do not establish the existence of a counterexample to Hippchen's conjecture.

## Exact minimum outside the cycle

Use $B,J,C,c,U,F,W$ as in Theorem 5. Assume $d=2a-1$, $a\ge5$, $c<2d-2$ and **$|W|=a$**. Thus the overlap is as small as the theorem allows. Write $z=|U\setminus W|$ and $D=(a-1)^2$. Then

| Length of the cycle | Least possible $z$ | Graph $F$ at the minimum |
|---|---:|---|
| $2a\le c<3a$ | $D$ | A clique on $W$ joined to $D$ independent vertices |
| $3a\le c<4a-4$ | $\lceil D/2\rceil$ | A clique on $W$ joined to a matching on $z$ vertices with at most one vertex left unmatched |

Every indicated minimum is attained for **every** integer $c$ in the corresponding range. The lower bound $c\ge2a$ follows because $|U|\ge d>a$ and every component outside $C$ sees all of $W$, as proved below.

## Proof

Theorem 5 gives a matching and isolated vertices outside $C$ in $F$. Deleting a singleton component shows that its vertex has degree at least $a$ in $F$ and is adjacent to all of $W$. Deleting a component of order two shows that it sends at least $2a-1$ edges to $W$. It therefore sees all $a$ sites, and all but at most one site see both ends of the edge. For each pair of distinct sites one can then use different ends of the edge. The resulting three-edge detour shows that **every** circular gap of $W$ is at least three whenever such a component exists. If all components are singletons, every gap is at least two. These comparisons only use marked edges of $F$ for the detour.

Put $e_W=e(F[W])$. For $c<3a$ we have
$$
0\le 2e(F)-d(|U|-1)=2e_W+z-(2a-1)(a-1).
$$
Deleting any singleton reduces this integer by exactly one and leaves at least two vertices. Minimality forces equality. Hence $z=(2a-1)(a-1)-2e_W\ge D$, with equality precisely when $W$ induces a clique.

In the remaining range the general edge count gives
$$
0\le 2e(F)-d(|U|-1)\le z+2\lfloor z/2\rfloor-D.
$$
Thus $z\ge\lceil D/2\rceil$. At this value the right side is zero, because a square is either 0 or 1 modulo 4. All edge bounds must be equalities, forcing the displayed structure. Conversely the displayed graphs attain the respective densities and are inclusion-minimal. For a subset with $1\le j<a$ clique vertices and $w$ other vertices, twice the edge count is at most $j(j-1)+(2j+1)w$. Here $2j+1\le d$. The inequality is strict compared with $d(j+w-1)$ for $j\ge2$ by the first term and for $j=1,w\ge1$ by the second. With no clique vertex use the matching bound for $w\ge2$. Keeping the whole clique but reducing $w$ loses density by the same strictly increasing numerical bounds as above.

To realize each length, start with the displayed minimum graph on $U$ and mark all vertices, including the new ones. In the first range, add $c-2a$ disjoint edges and $3a-c$ isolated vertices outside $U$. Join each new vertex to all of $W$ and add no edges to $U\setminus W$. The $a$ new components can be traversed cyclically between successive sites of $W$, giving length $c$. No longer cycle exists since at most $a$ gaps are available and at most $c-2a$ of them can use two vertices. In the second range add $c-3a$ disjoint triangles and $4a-c$ disjoint edges, again joined to $W$ only. The same proof works with at most $c-3a$ gaps of size three and all others of size at most two. Cycles avoiding $W$ have length at most three. The resulting graph is 2-connected because the clique has at least two vertices and is joined to all other vertices. The exhibited longest cycle meets $U$ exactly in $W$.

## 日本語要約

第2版の定理5で $d=2a-1$、かつ交点数が最小値 $a$ の場合に限る。このとき閉路の外に何点必要かも厳密に決まる。$k=4000$ の例で $d=25$、交点数がちょうど13なら、次の表の下限を得る。

| 閉路長 $c$ | 極小集合のうち閉路外の頂点数 | 極小集合全体の頂点数 | 下限を達成する場合の閉路外の形 |
|---|---:|---:|---|
| 36～38 | 144以上 | 157以上 | 144個の孤立点 |
| 39～47 | 72以上 | 85以上 | 36本の互いに素な辺 |

交点が14個以上のときに、この数値下限を使うことはできない。両行とも、各長さで実現例を構成できるのは一般の印付きグラフの範囲である。これを元の二本の最長道の構造と両立させられるかは別の問題として残る。特に前者では、閉路外の頂点の $F$ 内での隣接先が全て同じ13点になる。次に調べるべき対象は、これらの頂点を端点にする回転が、もう一方の最長道への接続をどれだけ保存するかである。
