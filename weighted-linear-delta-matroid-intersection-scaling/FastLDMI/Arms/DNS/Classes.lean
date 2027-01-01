import FastLDMI.Arms.DNS.Relabel
open Matrix Finset LDMI
open scoped Matrix
namespace FastLDMI.Arms.DNS
open Polar Dag Scalar

variable {V K : Type} [DecidableEq V] [Field K]
    {d : Axis V} {h : V → V} {B : Matrix V V K} {s t u q : Finset V}
    {i j r x y z : V} {n m a k : ℕ}

/-! # Exact proportionality classes of a changing segment -/

def Scale (B : Matrix V V K) (u : Finset V) (i j : V) :=
  ∃ c : K, c ≠ 0 ∧ ∀ x ∈ u, B i x = c * B j x

omit [DecidableEq V] in
theorem Scale.refl (B : Matrix V V K) (u : Finset V) (i : V) : Scale B u i i :=
  ⟨1,one_ne_zero,by simp⟩

omit [DecidableEq V] in
theorem Scale.symm (p : Scale B u i j) : Scale B u j i := by
  obtain ⟨c,cn,w⟩ := p
  exact ⟨c⁻¹,inv_ne_zero cn,fun x q => by rw [w x q,inv_mul_cancel_left₀ cn]⟩

omit [DecidableEq V] in
theorem Scale.trans (p : Scale B u i j) (q : Scale B u j r) : Scale B u i r := by
  obtain ⟨c,cn,w⟩ := p
  obtain ⟨d,dn,v⟩ := q
  exact ⟨c*d,mul_ne_zero cn dn,fun x h => by rw [w x h,v x h,mul_assoc]⟩

namespace Cells
variable {C : Cells V}

structure Valid (C : Cells V) (B : Matrix V V K) (s u : Finset V) : Prop extends C.Ground s where
  link : ∀ i ∈ s, ∀ j ∈ s, C.name i = C.name j → Scale B u i j

omit [DecidableEq V] in
theorem Valid.restrict (g : C.Valid B s u) (w : t ⊆ u) : C.Valid B s t := by
  refine ⟨g.toGround,?_⟩
  intro i p j q e
  obtain ⟨c,cn,r⟩ := g.link i p j q e
  exact ⟨c,cn,fun x a => r x (w a)⟩

theorem base_valid (B : Matrix V V K) (u : Finset V) (l : List V) :
    (base l).result.Valid B l.toFinset u := by
  refine ⟨base_ground l,?_⟩
  intro i _ j _ e
  rw [base_name] at e
  change i = j at e
  rw [e]
  exact Scale.refl _ _ _

/-- The nontrivial branch of a proportionality discovery. -/
structure Fusion (C : Cells V) (B : Matrix V V K) (s u : Finset V) (k : ℕ)
    (M : Measured (Cells V)) : Prop where
  valid : M.result.Valid B s u
  paid : M.time + 1000*M.result.credit s k + 900 ≤ 1000*C.credit s k

theorem Valid.join (g : C.Valid B s u) (p : C.leader s i) (q : C.leader s j)
    (e : i ≠ j) (r : Scale B u i j) : (C.join i j).Valid B s u := by
  refine ⟨g.toGround.join q e,?_⟩
  intro x a y b h
  rw [g.toGround.name_join i j a,g.toGround.name_join i j b] at h
  split at h <;> split at h
  next f v => exact g.link x a y b (f.trans v.symm)
  next f v =>
    have l := g.link x a i p.1 (f.trans p.2.symm)
    have m := g.link j q.1 y b (q.2.trans h)
    exact (l.trans r).trans m
  next f v =>
    have l := g.link y b i p.1 (v.trans p.2.symm)
    have m := g.link j q.1 x a (q.2.trans h.symm)
    exact ((l.trans r).trans m).symm
  exact g.link x a y b h

def fuseFee := steps [.read,.read,.read,.read,.read,.read,.jump,.read,.jump,.write]

def fuse (C : Cells V) (i j : V) : Measured (Cells V) :=
  let x := C.name i
  let y := C.name j
  let a := if (C.cell x).length ≤ (C.cell y).length then C.append x y else C.append y x
  ⟨a.result,a.time+fuseFee⟩

theorem Valid.fusion (g : C.Valid B s u) (p : C.leader s i) (q : C.leader s j)
    (e : i ≠ j) (r : Scale B u i j)
    (b : (C.cell i).length ≤ (C.cell j).length) (m : s.card ≤ 2^k) :
    C.Fusion B s u k ⟨(C.append i j).result,(C.append i j).time+fuseFee⟩ := by
  refine ⟨g.join p q e r,?_⟩
  have h := g.toGround.credit q e b m
  have z : (C.cell i).length ≠ 0 := fun x =>
    List.ne_nil_of_mem (g.toGround.own p) (List.length_eq_zero_iff.mp x)
  change (C.append i j).time + 10 + 1000*(C.join i j).credit s k + 900 ≤ _
  rw [append_time]
  omega

theorem Valid.fuse (g : C.Valid B s u) (p : i ∈ s) (q : j ∈ s)
    (e : C.name i ≠ C.name j) (r : Scale B u i j) (m : s.card ≤ 2^k) :
    C.Fusion B s u k (C.fuse i j) := by
  have a := g.toGround.lead p
  have b := g.toGround.lead q
  have z := g.link (C.name i) a.1 i p a.2
  have w := g.link (C.name j) b.1 j q b.2
  have h := (z.trans r).trans w.symm
  simp only [Cells.fuse]
  split
  next l => exact g.fusion a b e h l m
  next l => exact g.fusion b a e.symm h.symm (le_of_not_ge l) m

end Cells

end FastLDMI.Arms.DNS
