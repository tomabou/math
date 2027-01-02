import NR15.Flag.Manifest

/-! Tiny children consume one physical pair and one persistent
leaf. No scan of their degree-one history is needed. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Flag.Ordered
open NR53 NR53.Phys NR53.Phys.Drain NR53.Wedge NR53.Wedge.Recover
open NR53.Front Finset Matrix Module NR53.Skew NR53.Skew.Hubs
open NR15.Root.Tags NR15.Tier.Tree
open scoped Classical
variable {F : Type} [Field F] {N : ℕ}
  {p s : Fin N → ℤ} {h : Fin N → Pile F}
  {U H : Type} {D : Skew.Family F (Fin N) U} {R : Hubs D H}
  {P : H → FamilyOut F (Fin N)}
  {m : ℕ}
  {z : Layer R p s h P} {q : z.Tops → Tagged F (Fin N) (Fin m)}
  {k : H} {T : Set H} {i : Fin N}


open NR15.Root Submodule
variable {K : Type} {τ : Reprice.Task K N}
    {A : Matrix (Fin N) (Fin N) F} {f : (Fin m) → K} {pay : (Fin m) → ℤ}
    {Q : H → Tagged F (Fin N) (Fin m)}


open NR53.Phys.Bands
variable {x : Cabinet F} {g t : ℕ} {j : Fin N}



open NR53.Packing NR15.Tier NR15.Run
variable [DecidableEq F] {M : Fold.Panel F} {y : Publication F N (Fin m)}
    {d : Ledger F N (Fin m)} (r : Profile M x τ f)



variable {a : Fold.Slot x} {b₀ : Level.Sound N x}
open NR15.Tier

variable {Z Z' : TagTree.Array} {n n' v v' : ℕ} {u : Card} {θ : d.Slot → Fin N}
    (light : Paint x s)
    (leaves : Identifies M Z m)
    (room : max N m ≤ n)

def newborn (i j r : ℕ) (v : ℤ) : Card :=
  (((1,fun _ => j), (fun _ => decide (j < r)),(fun _ => v),fun _ => i),fun _ => j)

def tiny (M : Fold.Panel F) (g i : ℕ) :=
  let j := Fold.Panel.peer M i
  newborn (Fold.Panel.serial M i) j (Level.count (Fold.Panel.cabinet M))
    (Slice.wage (Fold.Panel.cabinet M) g j)

include light leaves room

theorem Dyad.available (w : Dyad M x s g i d) (e : AtCell x y s g i d)
    (b : Fold.Panel.cabinet M = Uncut.thin x) :
    Available x y s g i (tiny M g i.val) Z n 0 := by
  obtain ⟨j,l,a,u,q,t,rfl⟩ := w
  rw [tiny,a,b,Fold.thin_count,Fold.thin_wage]
  refine ⟨_,extra i (fun _ => j),e,?_,?_⟩
  · refine ⟨⟨rfl,?_,fun _ => light j,fun _ => rfl⟩,fun _ => j.isLt.trans_le ((le_max_left _ _).trans room),?_⟩
    · intro u s v t e
      have m : u < 1 := mem_range.mp s
      have z : v < 1 := mem_range.mp t
      omega
    intro k
    change TagTree.Valid Z n (Fold.Panel.serial M i.val) (({l} : Finset _).image Fin.val) (2+0)
    rw [Finset.image_singleton,u]
    exact TagTree.Valid.leaf (leaves l.val l.isLt) (l.isLt.trans_le ((le_max_right _ _).trans room))
  refine ⟨rfl,?_,?_,fun _ => rfl,fun _ => light j⟩
  · rintro (_|k)
    · exact e.resident
    exact q
  rintro (_|p) (_|q) h
  · rfl
  · exact (t (Eq.symm h)).elim
  · exact (t h).elim
  exact congrArg some (Subsingleton.elim (α:=Fin 1) p q)

end NR15.Flag.Ordered
