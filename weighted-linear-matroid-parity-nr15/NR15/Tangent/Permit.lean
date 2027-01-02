import NR15.Tangent.Meet

set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Tangent

open NR53 NR15.Root.High NR15.Root.High.Logbook
open scoped Classical
open Finset Matrix NR53.Skew NR53.Wedge NR53.Wedge.Spin.Crop
open NR53.Front NR53.Phys NR53.Branched NR53.Branched.Refill
open NR53.Repair.Actual NR15.Canopy NR15.Cedar NR15.Crag
open NR53.Phys.Bands NR15.Flag.Ordered NR15.Flag.Aux
open NR53.Phys.Bands.Level (depth past label)
variable {F : Type} [Field F] [DecidableEq F] {n m a b k l t : ℕ}
  {e : Fin m ↪ Fin n} {i j z : Fin m}
  {p p' q q' : Pile F} {x y : Cabinet F} {r : Fin n → Fin n} {s : Fin m → Fin m}
  {A N : Matrix (Fin n) (Fin n) F} {B : Matrix (Fin m) (Fin m) F}
  {D : Plate F n} {E : Plate F m} {L G : Set (Fin m)}

  {h : Fin n → Pile F} {h' : Fin m → Pile F} {f g : Replace.Packet F}
open NR15.Wade
local notation "P" => Old.area n f
local notation "Q" => Old.area m g
variable {f' : Replace.Packet F} {c : Fin m → ℕ} {o : ℕ}

variable {u : NR15.Flag.Aux.Log} {Z : Set (Fin n)}
def Admits (f : Replace.Packet F) (u : NR15.Flag.Aux.Log) (k : ℕ) (z : Fin n) :=
  u.2 z.val ≤ above f z f.1 k

def Open (n : ℕ) (f : Replace.Packet F) (u : NR15.Flag.Aux.Log) (k : ℕ) :=
  k < f.1 ∧ ∃ z ∈ Old.area n f k, Admits f u k z

structure Permit (n : ℕ) (f : Replace.Packet F) (u : NR15.Flag.Aux.Log)
    (Z : Set (Fin n)) : Prop where
  all : ∀ {k}, Open n f u k → ∀ z ∈ Old.area n f k, Admits f u k z
  clear : ∀ {k}, Open n f u k → Disjoint (Old.area n f k) Z
  pos : ∀ {k}, Open n f u k → ∀ z ∈ Old.area n f k, 3 < above f z f.1 k

theorem Permit.down (p : Permit n f u Z) (q : Open n f u k) (d : l ≤ k) {i : Fin n}
    (t : i ∈ P k) (a : i ∈ P l) : Open n f u l := by
  rcases d.eq_or_lt with rfl|w
  · exact q
  exact ⟨w.trans q.1,_,a,(p.all q _ t).trans ((Logbook.before a t (w.trans q.1) q.1).mpr w).le⟩

theorem selected (c₀ : Catalog n x f) (z : Level.Sound n x)
    {i : Fin n} (m : (i,a) ∈ nodes n x) (v : keeps u (i,a)) :
    ∃ k, Open n f u k ∧ P k = Level.cell x a i ∧ (f.2.1.2 k).1 = i.val ∧
      ∀ j ∈ P k, above f j f.1 k = a := by
  obtain ⟨k,d,y,l,b⟩ := Crag.available c₀ z m
  have r : i ∈ P k := y.symm ▸ Logbook.owner z m
  exact ⟨k,⟨d,i,r,(show u.2 i.val ≤ a from v).trans_eq (b _ r).symm⟩,y,l,b⟩

theorem Permit.suffix (p : Permit n f u Z) (c₀ : Catalog n x f) (z : Level.Sound n x)
    {i j : Fin n} (m : (i,a) ∈ nodes n x) (v : keeps u (i,a))
    (d : a < b) (h : j ∈ region x (i,a)) : keeps u (j,b) := by
  obtain ⟨k,d₀,y,_,r⟩ := selected c₀ z m v
  have m₀ : j ∈ P k := y.symm ▸ Set.mem_toFinset.mp h
  exact ((p.all d₀ _ m₀).trans_eq (r _ m₀)).trans d.le

end NR15.Tangent
