# Lean4Human publication

**Status: preparing**

The portal freezes the statement below and registers the exact [Lean target](../../targets/proposition/Target.lean). The [Mathesis worksheet](../../PROPOSITION.md) describes source review and admission.

## Title

    Does a full security center imply vertex transitivity?

## Original statement

    Let $G$ be a finite simple connected undirected graph with vertex set $V(G)$ and shortest-path distance $d$. For distinct vertices $u,v\in V(G)$, define
    $$
    V_{uv}=\{x\in V(G)\mid d(x,u)<d(x,v)\},\qquad
    g(u,v)=|V_{uv}|-|V_{vu}|.
    $$
    For each vertex $u$, its security number is
    $$
    s(u)=\min_{v\in V(G)\setminus\{u\}} g(u,v).
    $$
    The security center $S(G)$ consists of all vertices that maximize $s$. If $S(G)=V(G)$, must $G$ be vertex transitive? That is, for every pair of vertices $u$ and $v$, must there be a graph automorphism $\sigma$ with $\sigma(u)=v$?

## Source or original work

    Dinesh Pandey and Kamal Lochan Patra, Some new central parts of connected graphs, 2021 preprint, version one. Question Two dot Fifteen on page four. The authors cite P. J. Slater for the security center definition on page three.

## Definitions and assumptions

    The graph is finite, simple, connected and undirected. The minimum defining the security number applies when there are at least two vertices. A one-vertex graph is vertex transitive.
