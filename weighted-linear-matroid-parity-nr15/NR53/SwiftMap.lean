import NR53.FinchScatter
import NR53.EgretPrices

/-! The active-axis tag invariant. Codes zero and one are reserved for absence and the source. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR53.Front.Look.ScanEnv
open Finset Reserve Alarm OrderTree Reserve.Splice Reserve.Bundle Reserve.Head
open Skew Skew.Hubs Wedge Skew.Hubs.Delayed Scope
open Stages Phys Phys.Bands Activity Pilot
variable {F X : Type} [Field F] [DecidableEq F] {n : ℕ} {U H : Type} [Fintype U]
  {D : Family F (Fin n) U} {R : Hubs D H} {x : Cabinet F} {P : H → FamilyOut F (Fin n)}
  {w : Look R x P} {c : w.ScanEnv} {u v z : c.Place} {i : Fin n} {K C k t τ b e l j r m : ℕ}
variable {α κ α' : ℕ} {g : OrderTree.Log.Book}
open Reserve.Panel
variable {s : Pause F} {d₀ : Delayed.Desk F w.peel.Tops (Fin n)} {T : Finset ℕ}
  {q : Reserve.Index} {a : c.Place} {t₄ e₄ j₄ m₄ : ℕ}
variable (y : Look w.peel.hubs (hopBack x) w.peel.parts)
open Skew.Hubs.EndTime Wedge.Ladder Reserve.Recall Skew.Hubs.Guide Classical
open Reserve.Strand
variable {tips : Mem ℕ} {roots src : Ids} {i' : Fin n}
variable {S₁ : Mem ℕ} {p₉ : ℕ → ℕ × ℕ} {k₉ a₉ : ℕ}
variable {g₉ : Log.Book}

section

abbrev TagTable := ℕ × Mem ℕ × Mem ℕ

structure Tagged (w : Look R x P) (a : TagTable) : Prop where
  start : 2 ≤ a.1
  zero : a.2.1 0 = 0 ∧ a.2.2 0 = 0
  one : a.2.1 1 = 1 ∧ a.2.2 1 = 1
  range : ∀ i : Fin n, w.guide.active i → 2 ≤ a.2.1 (i.val+2) ∧ a.2.1 (i.val+2) < a.1
  read : ∀ i : Fin n, w.guide.active i → a.2.2 (a.2.1 (i.val+2)) = i.val+2

structure Redirect (w : Look R x P) (s : Pause F) (g : Log.Book) (d : Ids) : Prop where
  active : ActiveRead w g
  small : ∀ i, Reserve.occurs d i → i < n
  image : ∀ i : Fin n, w.guide.active i → ∃ j : Fin n, successorCode s (i.val+2) = j.val+2
  distinct : ∀ i j : Fin n, w.guide.active i → w.guide.active j →
    successorCode s (i.val+2) = successorCode s (j.val+2) → i = j
  outside : ∀ i : Fin n, w.guide.active i → ¬Reserve.occurs d i.val →
    successorCode s (i.val+2) = i.val+2

include y in
theorem Scanned.redirect (p : Scanned u s d₀ T t e j m l)
    (r : logFactor n ≤ c.β) (q : Log.Listed roots w.openingRoots)
    (b : roots.1 ≤ w.openingRoots.card) :
    Redirect w s c.tree (c.changesAt s roots).1 :=
  ⟨access_log c.file,fun _ h => p.front_bound y r q b h,
    fun i h => by
      obtain ⟨z,_,_,_,_,v⟩ := p.chosen_code h
      exact ⟨z,v⟩,
    fun _ _ a b => p.successor_inj a b,fun _ a z => p.unchanged_name y r q z a⟩

end

/-! Fresh addresses are disjoint from all old handles. The second pair of passes restores old handles for the transferred representatives. -/
def tagPair (b : Bool) (k v : ℕ) := if b then (k,v) else (v,k)

def newTag (b : Bool) (a : TagTable) (i : ℕ) := tagPair b (i+2) (a.1+i)

def oldTag (b : Bool) (a : TagTable) (s : Pause F) (g : Log.Book) (i : ℕ) :=
  if Log.member g i then tagPair b (successorCode s (i+2)) (a.2.1 (i+2)) else (0,0)

def freshTags (a : TagTable) (d : Ids) : Mem ℕ × Mem ℕ :=
  (scatterSlot a.2.1 (newTag true a) d,scatterSlot a.2.2 (newTag false a) d)

def shiftTags (n : ℕ) (a : TagTable) (s : Pause F) (g : Log.Book) (d : Ids) : TagTable :=
  let u := freshTags a d
  (a.1+n, scatterSlot u.1 (oldTag true a s g) d,scatterSlot u.2 (oldTag false a s g) d)

def firstTags (n : ℕ) : TagTable :=
  let r := tab 0 (n+2) (fun i => i)
  (n+2,r,r)

theorem first_tagged (w : Look R x P) : Tagged w (firstTags n) := by
  have h (i : ℕ) (e : i < n+2) : (firstTags n).2.1 i = i := tab_in 0 (fun i => i) e
  have u := h 0 (by omega)
  have v := h 1 (by omega)
  refine ⟨Nat.le_add_left ..,⟨u,u⟩,⟨v,v⟩,?_,?_⟩
  · intro i _
    rw [h _ (by omega)]
    exact ⟨by omega,show i.val+2 < n+2 by omega⟩
  intro i _
  rw [h _ (by omega)]
  exact h _ (by omega)

/-! One-time construction of both scalar tables in linear time. -/

abbrev TagIn (F : Type) := (ℕ × TagTable) × Pause F × Log.Book × Ids

def tagWork (z : TagIn F) := (z.2.2.2.1+1)*access (pauseHeight z.2.1)
def tagUnit (z : TagIn F) := (access (pauseHeight z.2.1):ℝ)

theorem tag_budget : Budget (tagUnit (F:=F)) :=
  access_budget (fun i : TagIn F => pauseHeight i.2.1)

theorem tag_full : Budget (fun z : TagIn F => (tagWork z:ℝ)) := by
  intro i
  apply Nat.one_le_cast.mpr
  exact Nat.mul_pos (Nat.succ_pos _) (by unfold access; omega)

/-! Payment for the destination and value together. The transfer uses both log queries. -/
theorem fixed_tagPair {k v : X → ℕ} (b : Bool) (d : Fixed F k) (e : Fixed F v) :
    Fixed F (fun i => tagPair b (k i) (v i)) := by
  cases b
  · exact e.pair d
  exact d.pair e

theorem pay_newTag (b : Bool) :
    Paid F (fun i : TagIn F × ℕ => (i.1,i.2)) (fun i => newTag b i.1.1.2 i.2)
      (fun i => tagUnit i.1) := by
  have z := Fixed.var (F:=F) (X:=TagIn F × ℕ)
  exact (fixed_tagPair b (z.snd.inc (.num 2)) (z.fst.fst.snd.fst.inc z.snd)).paid _
    (fun i => tag_budget i.1)

theorem pay_oldTag (b : Bool) :
    Paid F (fun i : TagIn F × ℕ => (i.1,i.2))
      (fun i => oldTag b i.1.1.2 i.1.2.1 i.1.2.2.1 i.2) (fun i => tagUnit i.1) := by
  let T := fun i : TagIn F × ℕ => tagUnit i.1
  have h : Budget T := fun i => tag_budget i.1
  have z := Fixed.var (F:=F) (X:=TagIn F × ℕ)
  have a := z.snd.inc (.num 2)
  have k := paid_successorCode (z.fst.snd.fst.paid (@id (TagIn F × ℕ)) h)
    (a.paid _ h) (fun _ => le_rfl)
  have y := Log.fixed_member z.fst.snd.snd.fst z.snd
  have v := z.fst.fst.snd.snd.fst.get a
  have p := Fixed.var (F:=F) (X:=Bool × ℕ × ℕ)
  exact ((y.paid _ h).pair (k.pair (v.paid _ h))).thenFixed
    (p.fst.branch (fixed_tagPair b p.snd.fst p.snd.snd) ((Fixed.num 0).pair (.num 0))) h

/-! One code for all inputs. Each of the four passes pays for its scalar writes, with both logarithmic lookups in the transfer. -/
def shiftBy (z : TagIn F) := shiftTags z.1.1 z.1.2 z.2.1 z.2.2.1 z.2.2.2

set_option maxHeartbeats 1400000 in
theorem paid_shiftBy (F : Type) [Field F] [DecidableEq F] :
    Paid F id (shiftBy (F:=F)) (fun z => (tagWork z:ℝ)) := by
  let U := tagUnit (F:=F)
  let T := fun i : TagIn F => (tagWork i:ℝ)
  have h : Budget T := tag_full
  have u : Budget U := tag_budget
  have z := Paid.input (F:=F) (a:=@id (TagIn F)) (T:=T)
  have b (i : TagIn F) : (i.2.2.2.1:ℝ)*U i ≤ T i := by
    unfold T U tagUnit tagWork
    rw [Nat.cast_mul]
    exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (Nat.le_succ _)) (Nat.cast_nonneg _)
  have t := (z.fst.snd.fst.pair z.fst.fst).thenFixed (Fixed.left.inc Fixed.right) h
  have v := z.fst.snd.snd
  have d := z.snd.snd.snd
  have r := paid_scatterSlot (p:=fun i : TagIn F => newTag true i.1.2)
    v.fst d h u b (pay_newTag true)
  have q := paid_scatterSlot (p:=fun i : TagIn F => newTag false i.1.2)
    v.snd d h u b (pay_newTag false)
  have y := paid_scatterSlot (p:=fun i : TagIn F => oldTag true i.1.2 i.2.1 i.2.2.1)
    r d h u b (pay_oldTag true)
  have w := paid_scatterSlot (p:=fun i : TagIn F => oldTag false i.1.2 i.2.1 i.2.2.1)
    q d h u b (pay_oldTag false)
  exact t.pair (y.pair w)

theorem shift_tags_program (F : Type) [Field F] [DecidableEq F] :
    ∃ (p : Code F (TagIn F) TagTable) (C : ℕ), ∀ z,
      (p.run z).1 = shiftBy z ∧ (p.run z).2 ≤ C*tagWork z := by
  obtain ⟨p,C,e⟩ := paid_shiftBy F
  refine ⟨p,C,fun z => ⟨(e z).1,?_⟩⟩
  have h : ((p.run z).2:ℝ) ≤ (C:ℝ)*(tagWork z:ℝ) := (e z).2
  exact_mod_cast h

end NR53.Front.Look.ScanEnv
