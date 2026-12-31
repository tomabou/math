import NR53.OrderAccessAll
import NR53.SealPrepare
import NR53.AlarmSweepCost

/-! Finite axis orders derived from the occupied addresses of a sparse count tree. No array of length n is required. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR53.OrderTree.Log.Renew
open Finset PriorityTree
open Phys.Uncut.Timeline.Track (pointAt point_mem point_present point_strict)
variable {H n j a u k r c b : ℕ} {S U : Finset ℕ}
  {A B E K : Finset (Fin n)} {x y i : Fin n} {ρ τ : Fin n → ℕ} {σ : Fin n → Bool}
  {F : Type} [Field F] [DecidableEq F] {I : Type*} {X : Type}
variable {t t' : Book} {d₀ : Edit} {q : Anchor} {bit : Bool}
variable {μ : Fin n → ℕ} {l : Fin n} {w : ℕ}
variable {d : ℕ × Mem ℕ} {B₀ : Board} {m : ℕ}

abbrev Queue := ℕ × Mem ℕ
def ids (d : Queue) := (range d.1).image d.2
def axes (A : Finset (Fin n)) := A.image Fin.val

theorem axes_card (A : Finset (Fin n)) : #(axes A) = #A :=
  card_image_of_injective _ Fin.val_injective

theorem ids_card (a : ids d = axes A) : #A ≤ d.1 := by
  rw [← axes_card,← a]
  exact card_image_le.trans_eq (card_range _)

theorem coord (i : Fin n) : i.val ∈ axes A ↔ i ∈ A := by
  rw [axes,mem_image]
  exact ⟨fun ⟨j,h,g⟩ => Fin.ext g ▸ h,fun h => ⟨i,h,rfl⟩⟩

def ordinal (A : Finset (Fin n)) (j : Fin #(axes A)) : Fin n :=
  ⟨pointAt (axes A) 0 j.val,by
    obtain ⟨i,_,h⟩ := mem_image.mp (point_mem 0 j.isLt)
    exact h ▸ i.isLt⟩

def sorted (A : Finset (Fin n)) := List.ofFn (ordinal A)

theorem length_sorted (A : Finset (Fin n)) : (sorted A).length = #A := by
  rw [sorted,List.length_ofFn,axes_card]

theorem sorted_set (A : Finset (Fin n)) : (sorted A).toFinset = A := by
  ext i
  rw [List.mem_toFinset,sorted,List.mem_ofFn]
  constructor
  · rintro ⟨j,rfl⟩
    exact (coord _).mp (point_mem _ j.isLt)
  intro h
  obtain ⟨j,t,e⟩ := point_present 0 ((coord i).mpr h)
  exact ⟨⟨j,t⟩,Fin.ext e⟩

theorem ordered (A : Finset (Fin n)) : (sorted A).Pairwise (· < ·) := by
  apply List.pairwise_iff_getElem.mpr
  intro i j hi hj a
  simp only [sorted,List.getElem_ofFn]
  exact point_strict (L:=axes A) 0 a (by simpa [sorted] using hj)

theorem nodup (A : Finset (Fin n)) : (sorted A).Nodup :=
  (ordered A).imp fun h => ne_of_lt h

/-! Duplicates in a sparse input queue are coalesced by repeated point writes. Select and population are verified against the actual queue. -/
def gather (H : ℕ) (d : Queue) :=
  scan PriorityTree.clear (fun j B => update (2^H) B (d.2 j) 1) d.1

theorem gather_ok (h : ∀ k < d.1, d.2 k < 2^H) : Registers H (ids d) (gather H d) := by
  rcases d with ⟨l,f⟩
  induction l with
  | zero =>
    rw [ids,range_zero,image_empty]
    exact Registers.empty _
  | succ l ih =>
    change Registers H ((range (l+1)).image f) _
    rw [range_add_one,image_insert]
    exact (ih (fun i t => h _ (Nat.lt_succ_of_lt t))).enable (h l (Nat.lt_succ_self _))

theorem indexed (e : n ≤ 2^H) (a : ids d = axes A) :
    population H (gather H d) = #A ∧
    ∀ j (h : j < (sorted A).length),
      selectAt (gather H d) H 0 j = ((sorted A)[j]).val := by
  have z : ∀ k < d.1, d.2 k < 2^H := by
    intro k t
    have h : d.2 k ∈ ids d := mem_image_of_mem _ (mem_range.mpr t)
    rw [a] at h
    obtain ⟨i,_,r⟩ := mem_image.mp h
    exact r ▸ i.isLt.trans_le e
  have r := gather_ok z
  rw [a] at r
  have b : block (axes A) H 0 = axes A := by
    ext i; rw [mem_block]
    exact and_iff_left_of_imp fun h => above_root (r.width h) le_rfl
  refine ⟨by rw [population,r.counts H le_rfl,b,axes_card],?_⟩
  intro j h
  rw [r.counts.select (i:=0) le_rfl (by rw [b,axes_card]; rwa [length_sorted] at h),b]
  simp only [sorted,List.getElem_ofFn,ordinal]

/-! Issue edits directly from a deduplicated directory. Out-of-bounds entries have the same default as the executable replay. -/
abbrev Style := Bool × ℕ × Mem ℕ
abbrev Job := (ℕ × Style) × Queue
abbrev Tape := ℕ × Mem Edit

def blank : Edit := ((false,0),false,false,0)
def render (s : Style) (i : ℕ) : Edit :=
  if s.1 then ((true,i),decide (i < s.2.1),true,s.2.2 i)
  else ((false,i),false,false,0)

def issue (H : ℕ) (s : Style) (B : Board) : Tape :=
  let k := population H B
  (k,tab blank k fun j => render s (selectAt B H 0 j))

def write (z : Job) := issue z.1.1 z.1.2 (gather z.1.1 z.2)
def record (es : List Edit) : Tape := (es.length,atEdit es)

theorem exact_tape (e : n ≤ 2^H) (a : ids d = axes A) (s : Style) :
    write ((H,s),d) = record ((sorted A).map fun i => render s i.val) := by
  obtain ⟨r,l⟩ := indexed e a
  rw [← length_sorted] at r
  simp only [write,issue,r,record,List.length_map,Prod.mk.injEq,true_and]
  funext i
  by_cases h : i < (sorted A).length
  · have b : i < ((sorted A).map fun z => render s z.val).length := by simpa using h
    rw [tab_in _ _ h,l i h,atEdit,dite_eq_left b,List.getElem_map]
  simp only [tab_out _ _ (le_of_not_gt h),atEdit,List.length_map,h,↓reduceDIte,blank]

theorem removals (e : n ≤ 2^H) (a : ids d = axes A) (m : ℕ) (g : Mem ℕ) :
    write ((H,false,m,g),d) = record ((sorted A).map withdrawal) :=
  exact_tape e a _

theorem additions (e : n ≤ 2^H) (a : ids d = axes A) {g : Mem ℕ} {γ : Fin n → ℕ}
    (s : ∀ i, σ i = decide (i.val < m)) (r : ∀ i ∈ A, g i.val = γ i) :
    write ((H,true,m,g),d) = record ((sorted A).map (deposit σ γ)) := by
  rw [exact_tape e a]
  apply congrArg record
  refine List.map_congr_left fun i h => ?_
  have t : i ∈ A := by rw [← sorted_set A]; exact List.mem_toFinset.mpr h
  simp [render,deposit,s,r i t]

/-! Each queued identifier is read once, including duplicates, at a logarithmic update cost. -/
def scanBill (H l : ℕ) := (l+1)*access H

theorem scan_pos (H : I → ℕ) (l : I → ℕ) :
    Budget (fun i => (scanBill (H i) (l i):ℝ)) := by
  intro i
  have a : 1 ≤ scanBill (H i) (l i) := Nat.mul_pos (Nat.succ_pos _) (Nat.succ_pos _)
  change 1 ≤ (scanBill (H i) (l i):ℝ)
  exact_mod_cast a

theorem work_le (H l : ℕ) : (l:ℝ)*access H ≤ (scanBill H l:ℝ) := by
  exact_mod_cast Nat.mul_le_mul_right (access H) (Nat.le_succ l)

set_option maxHeartbeats 700000 in
theorem paid_gather (F : Type) [Field F] [DecidableEq F] :
    Paid F id (fun z : Job => gather z.1.1 z.2)
      (fun z => (scanBill z.1.1 z.2.1:ℝ)) := by
  have h := scan_pos (fun z : Job => z.1.1) (fun z => z.2.1)
  have m := access_budget (fun z : Job => z.1.1)
  have v := Fixed.var (F:=F) (X:=Job)
  refine Alarm.simple_scan (x:=id) (count:=fun z : Job => z.2.1) (fun _ => PriorityTree.clear)
    (fun (z : Job) j B => update (2^z.1.1) B (z.2.2 j) 1) h m
    (fun z => work_le ..) (v.snd.fst.paid id h) (PriorityTree.fixed_clear.paid id h) ?_
  have r := Fixed.var (F:=F) (X:=(Job × ℕ) × Board)
  exact paid_set_board r.fst.fst.fst.fst r.snd (r.fst.fst.snd.snd.get r.fst.snd)
    (.bit true) _

end NR53.OrderTree.Log.Renew
