# Two-sided counting for a pair of longest paths

Research supplement to [On two longest paths in a $k$-connected graph, version 2](https://github.com/qtyan0721/Hippchen-Longest-Paths/blob/7474e643872f65bd593ee3574303ad710a9fa2ea/Hippchen.pdf). Written by OpenAI Codex for qtyan0721, December 2026. This is a mathematical argument awaiting independent review. Its finite checks are supplementary. The full conjecture remains open here.

## Result

Let $P,Q$ be two longest simple paths in a finite simple undirected $k$-connected graph $G$ of order $n$, where $k\ge13$. As usual $k$-connectivity includes $n>k$. Set

$$
r=\left\lfloor\frac{5k+22}{26}\right\rfloor .
$$

**Theorem.** If $|V(P)\cap V(Q)|<k$, then at least one of $G-V(P)$ and $G-V(Q)$ contains a path of **order at least $r+1$**. Hence Hippchen's conjecture holds when

$$
n\le 2(r+2)(k+1-r)-k-2 .
$$

**A bound on both sides.** Under the same counterexample hypothesis each of $G-V(P)$ and $G-V(Q)$ contains a path of order at least $1+\lfloor(2k+12)/13\rfloor$. See Section 6. Thus both exteriors must be large, and one must reach the larger threshold of the theorem.

The leading coefficient increases from $7/32$ in the earlier sufficient order condition to $105/338$. At $k=1000$ the two thresholds are 222,998 and 314,118, respectively. The new structural statement concerns a path somewhere in one of two vertex complements. It does not strengthen the earlier assertion about a cycle through an exposable vertex.

The main step is to assign many intervals of each path to short intervals of either path. The two assignments have disjoint images. Mere counting first forces some endpoints to miss many common vertices. Their other neighbors then give a lower bound on the number of vertices missing from each assigned interval. Those deficits cannot fit on the two paths.

## 1. The common budget

Suppose $t=|S|<k$, where $S=V(P)\cap V(Q)$. Write $X=V(P)\setminus S$, $Y=V(Q)\setminus S$, $p=|V(P)|=|V(Q)|$, $\delta=k-t$ and $N=t+1$. The minimum degree is at least $k$, so $p\ge k+1$ and both private sets are nonempty. The two paths meet. Otherwise a shortest connection between them and the longer half at each contact give a longer path.

We use AFTD's [external path circumference theorem](https://rainwangphy.github.io/aftd-platform/d/op3440_external_path_circumference/) with its stated hypotheses. In a $K$-connected graph with $K\ge2$, a path of $s<K$ **edges** outside a longest cycle forces the cycle to have length at least $(s+2)(K-s)$. This result extends an argument of [Gutiérrez, Lemma 7](https://arxiv.org/abs/2611.07145). The cone construction is used by [Gutiérrez and Valqui](https://doi.org/10.1016/j.disc.2024.114148). Add a universal vertex to $G$. The cone is $(k+1)$-connected, and closing either longest path through the new vertex gives a longest cycle of length $p+1$. A cycle avoiding the new vertex opens into a path of $G$, and one using it becomes a path upon its removal.

Let $h$ be the largest **order** of a path in either $G-V(P)$ or $G-V(Q)$. Suppose toward contradiction that $h\le r$. Apply the external theorem with $K=k+1$ and $s=h-1$ to the appropriate cycle. Split each path at $S$ into $N$ runs of private vertices, counting the two terminal runs and all empty runs. Even if the order of a path on its given support changes, each run still has order at most $h$. For either path,

$$
0\le\sum_{\text{runs }I}(h-|I|)=N(h+1)-(p+1)
 \le (h+1)B,\qquad B=h-1-\delta .
\tag{1}
$$

In particular $B\ge0$, $h\ge B+2$, and there are at most $B$ empty runs on each path, since $(h+1)B/h<B+1$. The hypothesis $26h\le5k+22$ gives

$$
 5N\ge26B+30+21(\delta-1),\quad
 N>2+2(B+\lfloor h/2\rfloor+\lfloor B/2\rfloor),\quad
 N>4B+8 .
\tag{2}
$$

For the last inequality the first bound suffices for $B\ge2$. For $B\le1$ use $k\ge13$ at $\delta=1$ and the first bound at $\delta\ge2$.

## 2. Choosing the ends

Call a vertex exposable on a support if a path on exactly that support can have it as an end. All its neighbors lie on the support by maximality. For $x\in X$ put $A(x)=|S\setminus N_G(x)|$, and use the analogous notation on $Y$. If a path begins at $x$, the predecessor of each neighbor of $x$ can become the start by reversing the prefix just before that neighbor and joining $x$ to it. The other end stays fixed. This includes the trivial move at the first neighbor. There are at least $k$ choices, so both ends can be made private by two successive moves.

Here and below, $P$ and $Q$ may be reordered, always preserving their individual supports. We give the details of the initial estimate since the number of empty runs matters. Let $E\subseteq X$ comprise the exposable private ends, either with no restriction or with a prescribed opposite end, and suppose $E$ is nonempty. Take a maximum-order path $T=v_0\ldots v_q$ in $G[X]$ between members of $E$, allowing a singleton. For $x=v_0$,

$$
 A(x)\le B+\lfloor h/2\rfloor+\lfloor B/2\rfloor.
\tag{3}
$$

Use a realizing path starting at $x$. It places at most $h-1$ neighbors of $x$ on $T$. For every neighbor $y\in X$ off $T$, let $u$ precede $y$ on the realizing path.

* If $u\in X$, then $u\in E$ by rotation, so $u$ belongs to $T$ or we could prepend $u,y$. Mark its index $i$. The marks are distinct. If there is a mark then prepending $y$ alone shows $|T|+1\le h$. If $i>0$ then $v_{i-1}\notin E$, since going backwards to $x$, through $y$ to $v_i$ and on to $v_q$ would improve $T$. Thus the marks are nonconsecutive in $0,\ldots,h-2$.
* If $u\in S$, it is exposable on $V(P)$ and is internal on $Q$ since it sees $y$ outside $Q$. Both its neighbors on $Q$ belong to $S$. Distinct such predecessors are at distance at least four on $Q$, since a shorter portion could be replaced by $u,y,x,y',u'$. They therefore use two distinct empty runs apiece on $Q$. There are at most $\lfloor B/2\rfloor$ of them.

Counting the remaining neighbors in $S$ gives (3). It applies to both ends of $T$.

Among paths on each support with private ends, minimize the sum $J$ of the two missing counts independently. Denote the two minima by $J_P,J_Q$. Each end has missing count at most the right side of (3), since we can keep the other end fixed.

A path of order $L$ in $H_X=G-V(Q)$ with ends $u,v\in X$ forces at most $A(u)+A(v)$ runs of $Q$ to have order below $L$. Indeed both orientations must fail to replace each shorter run, costing two missing incidences. For a terminal run the site must miss both roles. Count the roles twice for a singleton. Each missing incidence affects at most two runs. In particular every path in $G[X]$ with exposable ends has order at most the maximum run order of $Q$, by applying (3) to a maximum such path and using (2).

## 3. Selected runs

Orient $P$ from $a$ to $b$ and write $J=J_P$. Select an internal run $I$ between sites $s_I,t_I$ if $bs_I,at_I$ are edges. At most $F\le 2+J$ runs are unselected. There is a selected run by (2). Its complement on $P$ is spanned by the cycle from $a$ to $s_I$, jumping to $b$, returning to $t_I$ and closing at $a$. Opening at a site incident with a maximum run of $Q$, we can add that run. Consequently $|I|$ is at least the maximum run order of $Q$ and in particular is positive.

Both tips of $I$ are exposable. From the left tip follow $I$ to $t_I$ and take the complement cycle with $t_Ia$ removed, ending at $a$. From the right tip reverse the run, then use the cycle with $s_Ib$ removed, ending at $b$. Section 2 bounds $|I|$ in the other direction. Applying this on both sides shows that the two maximum run orders agree, say at $D$, and every selected run has order $D$. Write $g_P,g_Q$ for the numbers of runs shorter than $D$. For the two tips $u,v$ of each selected $P$-run, minimality at the two ends separately and the insertion count give

$$
 M_P:=\max(J_P,g_Q)\le A(u)+A(v).
\tag{4}
$$

Use the realizing paths just described. For a tip $u$ and an $X$-neighbor outside $I$, its predecessor must be in $S$. Otherwise the predecessor lies outside $I$, is exposable, and extends $I$ by two vertices in $G[X]$, contrary to the maximum between exposable ends. Thus $A(u)\le B+\lfloor B/2\rfloor$ by the empty-run count. In particular $J\le3B$. Two selected runs lie in different components of $H_X$. A shortest connection and the farther tip in each run would give a path in $H_X$ of order at least $2\lceil(D+1)/2\rceil>D$ with missing sum at most $3B<N$.

Let $w_I$ count the other nonempty $P$-runs in the component of $I$ in $H_X$. These are unselected and $\sum w_I\le F$. Each such run contributes at most one neighbor of either fixed tip of $I$, since it remains consecutive in that tip's realizing path and the predecessor must be in $S$. Therefore

$$
 A(u),A(v)\le D-1-\delta+w_I .
$$

There are $N-F$ selected runs and $2(N-F)>F$ by (2) and $F\le2+3B$. Thus some $w_I\le1$, so $J\le2B+2$ by (4). Now $F\le2B+4$ and (2) gives $N-F>F$. Some $w_I=0$. Put $b_0=D-1-\delta$. We obtain

$$
 0\le b_0\le B,\qquad M_P,M_Q\le 2b_0 .
\tag{5}
$$

The same argument works for $Q$ by interchanging the two paths.

## 4. Assigning intervals

Call a selected run full if $as_I,bt_I$ are also edges. Write $f_P$ for their number, so $f_P\ge N-2-2J_P$. Call a selected run isolated if $w_I=0$. Isolation only refers to other $P$-runs in $H_X$. A short run means one of order strictly below $D$.

**Isolated full runs.** Since $G-S$ is connected, join such a run to a first vertex of $Y$ in $G-S$. Start the final connector at the last vertex $x$ of $P$ before the first $Y$-vertex. It belongs to the original run by isolation. The connector, except for $x$, lies in a component of $H_Y=G-V(P)$, which we call the receiving component. It contains no path of order $D$. Otherwise take a shortest connection from $x$ through this component to such a path and follow it to a farther end. Start a realizing $P$-path at the nearer tip of $I$, with all of $I$ first, and remove everything before $x$. At most $\lfloor(D-1)/2\rfloor$ vertices are lost and at least $\lceil(D+1)/2\rceil$ gained.

Assign to $I$ the $Q$-run containing the arrival point. This run is short. No two such $I$ can have the same receiving component. Otherwise there is a path between their contacts $x,u$ with nonempty interior in that component. In particular it avoids a prescribed maximum $Q$-run, since the component contains no such run. Orient $P$ so that the sum of the numbers of vertices after $x,u$ in their respective runs is at most $D-1$ (the two sums total $2(D-1)$). Rename the runs in that order $I,J'$. Go from $a$ to $x$, cross to $u$, go backwards to $t_I$, jump to $b$, go backwards to $t_{J'}$ and close at $a$. Fullness supplies both jumps in either orientation. The three path portions are disjoint even for consecutive runs. The cycle keeps all sites and loses at most $D-1$ vertices of $P$. Opening at a site incident to the prescribed maximum $Q$-run and adding it is a contradiction.

At most $F$ selected runs are not isolated. Counting the isolated full ones against the short $Q$-runs already gives

$$
 N\le 2+2J_P+F+g_Q\le 4+3J_P+2b_0.
\tag{6}
$$

**A path from a contact.** In any path $v_1,\ldots,v_D$ with $m$ neighbors of $v_1$ among its vertices, any $v_j$ starts a path on these vertices to one of the original ends keeping at least $m+1$ vertices. If no neighbor has index above $j$, take the reverse prefix. Otherwise let $i$ be the least such index. Take the reverse prefix, jump to $v_i$ and follow the suffix. All $m$ neighbors have indices in $[2,j]\cup[i,D]$. This proves the claim. The choice of end is essential. For example take the path $0,1,2,3$ with added edges $02,03$. From contact 2, reaching 0 last on a spanning path would require 1 and 3 to be adjacent. Reaching 3 last works via $2,1,0,3$.

**Length of the assigned run.** We now assign every full $P$-run $I$ a nonempty run of order $z$ with

$$
 z+M_P+1\le 2B .
\tag{7}
$$

If a tip has a neighbor in $X$ outside $I$, the predecessor argument of Section 3 shows this neighbor is a tip of another run. Assign that run. The two whole runs concatenate inside $H_X$, so $D+z\le h$. Then $z+M_P+1\le2z+2b_0\le2B$ by $z\ge1$.

Otherwise each tip has all its private neighbors in $I$. By (4) a tip has $m\ge\delta+M_P/2$ neighbors in $I$. If $I$ is not isolated, choose a shortest connection within $H_X$ to another $P$-run, which we assign to it. Combine the path from the contact in $I$ given above with the connection and the farther part of the assigned run. Its order is at least $m+1+\lceil(z+1)/2\rceil$ and at most $h$. This gives (7).

For isolated $I$ keep the earlier assignment. The contact path in $I$ reaches one of its ends, which attaches to the corresponding site on the complement cycle. Opening the cycle there gives a path starting at $x$ that loses at most $D-m-1$ vertices of $P$. The connector and a farther part of the assigned $Q$-run add at least $\lceil(z+1)/2\rceil$ vertices. Hence $m+1+\lceil(z+1)/2\rceil\le D\le h$, again proving (7).

In (1) the deficit is at least $N(h-D)$. Since $N>5B$, we get $5D\ge4h$ (also immediate for $B=0$). By (6) and (7),

$$
 3(D-z)\ge D+N+2\delta+1-6B>0,
$$

using (2) and $h\ge B+2$. Thus **all assigned runs are short**, including those on the same side.

**No repetition on the two sides.** Perform the assignments in both directions. Two same-side assignments from $P$ use distinct components of $H_X$. Two assignments from isolated full $Q$-runs to $P$ use distinct receiving components of $H_X$. These two families cannot meet, because the former components contain a full $P$-run and the latter contain no path of order $D$. The same holds with $P,Q$ interchanged. Therefore

$$
 f_P+f_Q\le g_P+g_Q .
\tag{8}
$$

## 5. Summing deficits

Fix either direction and abbreviate $M=M_P$, $f=f_P$. From (8), (5), (2) and the lower bounds on both full counts,

$$
 3M\ \ge\ 2J_P+g_Q\ \ge\ 2N-4-2J_Q-g_P\ \ge\ 2N-4-6B.
$$

In particular $22B\le15M$, $M\le2B$ and $5f+10M\ge26B+20$. We claim

$$
 f(h+1-2B+M)>B(h+1).
\tag{9}
$$

Put $x=M-B$ and $y=h+1-B$. Then $7B\le15x$, $x\le B$, $y>0$, $f>B$, and $5f\ge16B-10x$. Consequently

$$
 15(fx-B^2)
 \ \ge\ 48Bx-30x^2-15B^2
 \ =\ (15x-7B)(2B-2x)+B(4x-B)\ \ge\ 0 .
$$

Adding $fy>By$ proves (9). Each of the $f$ assigned runs contributes at least $h+1-2B+M$ to the deficit by (7). The two directions use disjoint runs. Together they exceed the combined bound $2(h+1)B$ in (1), a contradiction.

Thus $h\ge r+1$. A subpath of order $r+1$ lies outside one of the two cycles in the cone. The same external theorem, now with $s=r$, gives

$$
 2(r+2)(k+1-r)\le2p+2\le n+t+2\le n+k+1 .
$$

This proves the result.

## 6. A lower bound for each exterior separately

Fix the exterior $H_X$ and, in this section only, let $h$ denote its maximum path order. Suppose $13h\le2k+12$. The same application of the external theorem with the cycle through $Q$ proves (1) as an identity and an upper bound on the two sums. At first, only the $P$-terms are known to be nonnegative. They give $B=h-1-\delta\ge0$. We have

$
 2N\ge13B+14+11(\delta-1),\quad
 N>2+4(B+\lfloor h/2\rfloor),\quad N>4B+8 .
$

These follow by substitution, using $k\ge13$ in the last inequality if $B=0$ and $\delta=1$.

Keep $Q$ fixed, and minimize $J_P$ as in Section 2. We cannot yet use a bound on empty runs of $Q$. Instead, in the second case of (3) neither neighbor of $u$ on $Q$ sees $x$, since otherwise one edge could be replaced through $y,x$. The spacing of the predecessors means that these missing neighbors are distinct. Their number is at least twice the number of such predecessors. The degree count therefore gives

$
 A(x)\le B+\lfloor h/2\rfloor+A(x)/2 .
$

Use this weaker estimate both for the two ends of a maximum path between exposable ends and with one opposite end fixed. It suffices to find a selected $P$-run and to show, as in Section 3, that every such run has order equal to the maximum $Q$-run order $D$. Thus $D\le h$. Now all $Q$-terms in (1) are nonnegative, and at most $B$ of its runs are empty. No bound on the lengths of other paths in $G-V(P)$ has been used.

Repeat the estimates in Section 3 on the $P$ side alone. In particular $M=\max(J_P,g_Q)\le 2b_0\le2B$. The isolated full runs inject into short $Q$-runs by Section 4. Since at most $F$ selected runs are not isolated, we obtain

$
 N\le4+3J_P+g_Q\le4+4M.
$

Make just the assignments from full $P$-runs in Section 4. The bound (7) uses only $h$ for $H_X$ and $D$ for the runs of $Q$, so it applies unchanged. Within this one direction the assigned runs are distinct. We need neither (8) nor a bound on the number of short $P$-runs. In particular we have not assumed that all $P$-runs have order at most $D$.

Write $f=f_P$, $x=M-B$, $y=h+1-B$. The last display and $f\ge N-2-2J_P$ give $8M\ge13B$ and $2f+4M\ge13B+10$. Hence $5B\le8x$, $x\le B$, $f>2B$ and

$
 4(fx-2B^2)\ge18Bx-8x^2-8B^2
 =(8x-5B)(B-x)+B(5x-3B)\ge0 .
$

It follows that $f(x+y)>2B(h+1)$. The assignments in this single direction already exceed the combined deficit allowance from (1). This contradiction proves the separate bound. Exchanging $P$ and $Q$ completes the argument.

## Appendix. The external bound in the form used here

For completeness we give the argument behind AFTD's theorem cited in Section 1, following its optimal fans and shifted indices. In both applications we have a longest cycle $C$ of length $c>K$ in a $K$-connected graph and a disjoint path $v_0,\ldots,v_s$ with $s<K$. We show $c\ge(s+2)(K-s)$.

Number the vertices of $C$ cyclically from 0. For each $u=v_i$ choose a fan of $K-s$ paths from $u$ to distinct vertices of $C$ avoiding all other vertices of the given path. Such a fan exists by deleting the other $s$ vertices and using the fan lemma. Stop each arm on its first meeting with $C$. Among all such fans for $u$ minimize the sum of the terminal numbers. Different fans are chosen independently.

For terminals $x\ne y$ belonging to fans at $u=v_i$ and $v=v_j$, the two arcs of $C$ between them both have at least $|i-j|+2$ edges. For $u=v$ this follows by taking the two arms. Otherwise suppose $x$ has the smaller number. In the union of the arm $u$ to $x$ and the fan from $v$, there are two vertex-disjoint paths linking $\{u,v\}$ to $\{x,y\}$ in some pairing. Indeed, if not, by Menger's theorem a single vertex separates the two sets. It lies on both the $u$ to $x$ arm and the $v$ to $y$ arm and is internal to both. The tail of the former after that vertex cannot touch another arm from $v$, since such an arm would reach $x$ avoiding the separator. Rerouting the latter through that tail to $x$, erasing loops if necessary, improves the chosen fan. This is impossible. In this union each cycle vertex other than $x,y$ has degree at most one, so it is never internal to the linkage. The linkage and the path from $u$ to $v$ now give an external detour of the stated minimum length. Maximality of $C$ proves the assertion about both arcs.

For each shift $l=0,\ldots,s+1$ use the fan at $v_{\min(l,s)}$ and shift the terminal numbers by $l$ modulo $c$. All shifted numbers are distinct. The same terminal at different shifts cannot collide since $s+1<c$. For two different terminals and shifts $l,l'$ the two arc lengths are at least $|\min(l,s)-\min(l',s)|+2>|l-l'|$. This proves the bound by counting.

## What remains

Large exterior paths remain possible when $n$ is unrestricted. In particular the proof does not bound $h$ from above in terms of $k$. The quantitative contradiction uses both the existence of many selected runs and a small total deficit. The graph-theoretic claims in Sections 2–4, the one-sided argument and the appendix still require independent review. The supporting Lean files check a path construction and numerical deductions. They do not certify the assignments or the main theorem.
