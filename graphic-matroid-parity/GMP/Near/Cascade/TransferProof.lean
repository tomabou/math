import GMP.Near.Cascade.Transfer

/-!
# Induction over all top-down visits
-/

namespace GMP.Near.Cascade.Trace

open GMP.Cluster GMP.Cost GMP.Near.Fixed GMP.Near.Visit GMP.Near.Route GMP.Near.Codec
open GMP.Reduction.ArrayCode

variable {k R K i j n : ℕ} {g : Request} {a w : Array ℕ}

theorem Ready.descend (h : Ready k R K g) (hi : i < stripe k)
    (hj : j < steps (arity k) g.z.x.H) (pos : host k (g,j) ≠ 0)
    (nz : j%(g.z.x.H+1) ≠ 0)
    (before : ∀ d < j*stripe k+i, Hit k g d (load w d)) :
    let u := host k (g,j)
    let v := g.z.x.par u
    let r := Directory.index v (i/Archive.width k)
    let t := owner k g j i
    let p := load w ((j-1)*stripe k+i)
    let d := Virtual.side g.z.x.s g.z.x.a v u
    Directory.Found g.w t (probe k g i) (Directory.jump g.w r t (probe k g i) p d) := by
  obtain ⟨gt,child⟩ := h.first.tower_parent h.base.tree h.fit hj pos (Nat.pos_of_ne_zero nz)
  have parent : g.z.x.par (host k (g,j)) = host k (g,j-1) := child.2.2
  have eq := h.child_eq hi (j := j) child
  have smaller : (j-1)*stripe k+i < j*stripe k+i :=
    Nat.add_lt_add_right (Nat.mul_lt_mul_of_pos_right (by omega) (stripe_pos k)) _
  have prev := before _ smaller
  simp only [Hit,pair_div _ hi,pair_mod _ hi] at prev
  have positive : host k (g,j-1) ≠ 0 := Nat.ne_of_gt child.2.1
  have first := h.live hi (j := j-1) (by omega) positive
  have far := h.live hi hj pos
  rw [← eq] at far
  have found := (prev positive).descend h.base h.progress first far
  rw [eq] at found
  dsimp only
  rw [parent]
  exact found

theorem Ready.step (h : Ready k R K g) (roots : Roots k g a) (hn : n < count k g)
    (before : ∀ d < n, Hit k g d (load w d)) :
    Hit k g n (transfer k ((g,a),n,w)) := by
  let j := n/stripe k
  let i := n%stripe k
  have hi : i < stripe k := Archive.imod n (stripe_pos k)
  have hj : j < steps (arity k) g.z.x.H := Archive.idiv hn (stripe_pos k)
  intro pos
  have shape :
      transfer k ((g,a),n,w) = if host k (g,j) = 0 then 0
        else if j%(g.z.x.H+1) = 0 then load a i
        else
          let u := host k (g,j)
          let v := g.z.x.par u
          let r := Directory.index v (i/Archive.width k)
          let t := owner k g j i
          let p := load w ((j-1)*stripe k+i)
          let d := Virtual.side g.z.x.s g.z.x.a v u
          Directory.jump g.w r t (probe k g i) p d := rfl
  rw [shape,ite_eq_right pos]
  split
  next zero =>
    have top : owner k g j i = root k g i := by
      rw [owner,h.root_eq hj pos zero,root]
    rw [top]
    exact roots _ hi
  next nz =>
    apply h.descend hi hj pos nz
    rwa [show j*stripe k+i = n from Archive.iadd ..]

theorem work (k H : ℕ) :
    steps (arity k) H * stripe k + 1 ≤ (arity k * stripe k + 1)*(H+1) := by
  unfold steps
  rw [Nat.add_mul,Nat.mul_right_comm]
  omega

theorem transfers_spec (F : Type) [Field F] [DecidableEq F] (k : ℕ) :
    ∃ C : ℕ, ∀ R K g a, Ready k R K g → Roots k g a →
      let y := transfers F k (g,a)
      Done k g y.1 ∧ y.2 ≤ C*(g.z.x.H+1) := by
  obtain ⟨A,all⟩ := series_spec (lengthFormula (F := F) k) (transferFormula k)
  refine ⟨A*(arity k*stripe k+1),?_⟩
  intro R K g a h roots
  obtain ⟨yes,cost⟩ := all (g,a) (Hit k g) (fun _ hn _ => h.step roots hn)
  refine ⟨yes,cost.trans ?_⟩
  rw [Nat.mul_assoc]
  exact Nat.mul_le_mul_left _ (work k _)

end GMP.Near.Cascade.Trace
