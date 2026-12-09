# Small and large quasi-kernels

A Lean 4 formalization of Theorem 1.1 of *Iterated-logarithm improvements for small and large quasi-kernels*.

The theorem gives two absolute constants and a size threshold. Above that threshold, every finite digraph has an outward quasi-kernel whose closed out-neighborhood has size at least a constant times $n^{2/3}\ell(n)^{1/3}$. A source-free digraph also has an outward quasi-kernel that omits at least a constant times $n^{3/4}\ell(n)^{1/4}$. Here $\ell(n)=1+\log_2^* n$.

The proof combines a disjoint-class sampling argument for the mean forward-set size, an eligible-pool bound, and a covering-family estimate. It uses the covering family on the whole digraph for the large bound and on the complement of a minimum quasi-kernel for the small bound.

The package also formalizes the earlier bounds with constants $1/64$ and $1/768$ in `QuasiKernelBounds.spiroBounds`. [Spiro, Theorem 1.4](https://arxiv.org/html/2611.22881v1#S4)

## Build

Install Elan and run these commands from the repository root.

```sh
lake exe cache get
lake build
```

The project pins Lean 4.30.0 and Mathlib commit `c5ea00351c28e24afc9f0f84379aa41082b1188f`. GitHub Actions runs the build on pushes and pull requests.

Import `QuasiKernelBounds` to use the results.

```lean
import QuasiKernelBounds

#check QuasiKernelBounds.iteratedLogarithmBounds
#print axioms QuasiKernelBounds.iteratedLogarithmBounds
```

The main theorem is in [QuasiKernelBounds/ClosedBounds.lean](QuasiKernelBounds/ClosedBounds.lean). Its statement and submitted proof are tracked on [Prove2Me](https://prove2.me/theorems/c1646c06-7b88-5057-adbd-ee7404a4a2a7).

## License

[Apache License 2.0](LICENSE).
