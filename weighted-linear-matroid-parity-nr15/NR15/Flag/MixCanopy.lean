import NR15.Flag.MixSieve
import NR15.Flag.MixColor
/-! Inclusive prefixes of arm packets give the archive registry,
without keeping or restoring per-step copies of old values. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Flag.Aux.Mix
open NR53 NR15.Run NR15.Flag.Numerical Finset Module
open scoped Classical
variable {F : Type} [Field F] [DecidableEq F] {N : ℕ} {c : Bool}
    {i j k l n m o p t r h : ℕ} {δ : ℝ}
    {ι : Type} {T : ι → ℝ}

variable {P P' Q Q' R R' : Reg F N} {a b b₁ : Shelf}
    {B : Form F N} {A G H : Grid F} {u v : Fin N → F}

open Ordered Bundle Weave Crossing
variable {s : Fin N → ℤ} {uid : Fin N → ℕ} {Z : Beam.Surface F N}
    {d : Mem (Pulse.Event F)} {X : Mem Bundle.Packet} {z w w₀ : Mem ℕ}
    {Y : Lace.Vectors F N}

open NR15.Root.DNS

abbrev Pack := ℕ × Mem Bundle.Packet
def consecutive (m : ℕ) : Ids := (m,tab 0 m id)

theorem consecutive_mem : i ∈ Tile.names (consecutive m) ↔ i < m := by
  constructor
  · intro h
    obtain ⟨k,u,rfl⟩ := mem_image.mp h
    have e : k < m := mem_range.mp u
    change tab 0 m id k < m
    rw [tab_in _ _ e]
    exact e
  intro h
  exact mem_image.mpr ⟨i,mem_range.mpr h,tab_in 0 id h⟩

namespace Pack
def list (x : Pack) := consecutive (x.1+1)
def size (x : Pack × ℕ) := Bundle.count (x.1.2 x.2)
def code (x : (Pack × ℕ) × ℕ) :=
  let d := x.1.1.2 x.1.2
  tag (Bundle.name d x.2) (Bundle.black d x.2)
def pack (x : Pack) := (Flatten.table list size (fun _ => false) code (fun _ => false) x).1
def shelf (x : Pack) := classify (pack x)
def effort (x : Pack) := ∑ i ∈ range (x.1+1), (Bundle.count (x.2 i)+1)
variable {x : Pack}

theorem name (x : Pack) :
    member (shelf x) c i ↔ i ∈ saved x.2 c x.1 := by
  rw [shelf,classify_member,mem_saved]
  constructor
  · rintro ⟨q,h,r⟩
    rw [pack,Flatten.mem_table] at h
    obtain ⟨k,m,l,y,e⟩ := h
    rw [← e] at r
    obtain ⟨w,u⟩ := (decode _).mp r
    exact ⟨k,Nat.le_of_lt_succ (consecutive_mem.mp m),mem_pool.mpr ⟨l,y,w,u⟩⟩
  rintro ⟨k,m,u⟩
  obtain ⟨l,y,w,e⟩ := mem_pool.mp u
  exact ⟨code ((x,k),l),Flatten.mem_table.mpr
    ⟨k,consecutive_mem.mpr (Nat.lt_succ_of_le m),l,y,rfl⟩,(decode _).mpr ⟨w,e⟩⟩

theorem recorded : Records (shelf (t,X)) (cabinet X Y t) := by
  intro c i
  rw [name]
  exact ⟨fun h => ⟨_,h,rfl⟩,fun h => h.choose_spec.1⟩

theorem measure (x : Pack) :
    (∑ i ∈ range (list x).1, (size (Flatten.key list x i)+1)) = effort x := by
  refine sum_congr rfl ?_
  intro i h
  have e : (list x).2 i = i := tab_in 0 id (mem_range.mp h)
  rw [Flatten.key,e]
  rfl

theorem effort_eq (x : Pack) : effort x = (pack x).1 + (x.1+1) := by
  rw [← measure,pack,Flatten.table,Flatten.size_built,sum_add_distrib]
  simp only [sum_const,card_range,smul_eq_mul,mul_one]
  rfl

variable {q : ι → Pack} (h₀ : Budget T) (p₀ : ∀ i, (effort (q i):ℝ) ≤ T i)
include p₀ h₀
theorem paid_list : Paid F q (list ∘ q) T := by
  have f : Fixed F (fun x : Pack => x.1+1) := by circuit
  have e : ∀ i, (((q i).1+1:ℕ):ℝ) ≤ T i :=
    fun i => (Nat.cast_le.mpr (show (q i).1+1 ≤ effort (q i) by rw [effort_eq];omega)).trans (p₀ i)
  exact (f.paid q h₀).pair (f.payTab (Fixed.num 0) Fixed.var.snd q h₀ e)

theorem paid_pack : Paid F q (pack ∘ q) T := by
  let a (i : ι) := (q i,list (q i))
  let d (x : (Pack × Ids) × ℕ) := size (x.1.1,x.2)
  let f (x : ((Pack × Ids) × ℕ) × ℕ) := code ((x.1.1.1,x.1.2),x.2)
  have g := (Fixed.var (F:=F) (X:=Pack)).paid q h₀
  have u : Paid F a (Flatten.table Prod.snd d (fun _ => false) f (fun _ => false) ∘ a) T :=
    Flatten.paid Fixed.var.snd (by unfold d; circuit) (Fixed.bit false) (by unfold f; circuit)
      (Fixed.bit false) h₀ (fun i => by
        have e := p₀ i
        rw [← measure] at e
        exact e)
  exact (g.pair (paid_list h₀ p₀)).seq u.fst

theorem paid_shelf : Paid F q (shelf ∘ q) T :=
  (paid_pack h₀ p₀).seq (classify_paid h₀ (fun i =>
    (Nat.cast_le.mpr (show (pack (q i)).1 ≤ effort (q i) by rw [effort_eq];omega)).trans (p₀ i)))

end Pack
end NR15.Flag.Aux.Mix
