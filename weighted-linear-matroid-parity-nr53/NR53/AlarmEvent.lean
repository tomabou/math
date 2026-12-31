import NR53.AlarmShift
import NR53.AlarmLeaves
import NR53.TourCost

/-! The root compares only the best target at slope one with the best at slope two. The integer key is twice the time remaining, including zero or a negative value for an overdue record. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR53.Alarm
open Finset
variable {F X : Type} [Field F] [DecidableEq F] {I : Type*} {T : I → ℝ}
  {n m k p i j r s t w c l d : ℕ}

section
variable {A B : Set Atom} {x y : Atom} {u v : Tag}
variable {a b : Pick} {h g : Panel}
variable {E : ℤ}

def atTime (E : ℤ) (x : Atom) := doubled (E-x.2.2) (bucket x)
def earlier (E : ℤ) (a b : Pick) :=
  if a.1 then if b.1 then if atTime E a.2 ≤ atTime E b.2 then a else b else a else b
def lead (E : ℤ) (h : Panel) := earlier E h.2.1 h.2.2

structure Earliest (E : ℤ) (A : Set Atom) (a : Pick) : Prop where
  present : a.1 = true → a.2 ∈ A ∧ 0 < bucket a.2
  minimum : ∀ x ∈ A, 0 < bucket x → a.1 = true ∧ atTime E a.2 ≤ atTime E x

theorem atTime_le (E : ℤ) (s : bucket x = bucket y) (t : x.2.2 ≤ y.2.2) :
    atTime E y ≤ atTime E x := by
  unfold atTime doubled
  rw [s]
  split_ifs <;> omega

theorem earlier_left (E : ℤ) (e : a.1 = true) (b : Pick) :
    (earlier E a b).1 = true ∧ atTime E (earlier E a b).2 ≤ atTime E a.2 := by
  rw [earlier,ite_eq_left e]
  split
  · rename_i t
    split
    · exact ⟨e,le_rfl⟩
    · exact ⟨t,le_of_not_ge (by assumption)⟩
  · exact ⟨e,le_rfl⟩

theorem earlier_right (E : ℤ) (a : Pick) (e : b.1 = true) :
    (earlier E a b).1 = true ∧ atTime E (earlier E a b).2 ≤ atTime E b.2 := by
  rw [earlier,ite_eq_left e]
  split
  · rename_i t
    split
    · exact ⟨t,by assumption⟩
    · exact ⟨e,le_rfl⟩
  · exact ⟨e,le_rfl⟩

theorem Ranks.first (s : Ranks A h) (E : ℤ) : Earliest E A (lead E h) := by
  constructor
  · have u : Sound A 1 h.2.1 := s.valid 1 (by decide)
    have v : Sound A 2 h.2.2 := s.valid 2 (by decide)
    unfold lead earlier
    split_ifs <;> intro e
    · exact ⟨(u e).1,by rw [(u e).2];decide⟩
    · exact ⟨(v e).1,by rw [(v e).2];decide⟩
    · exact ⟨(u e).1,by rw [(u e).2];decide⟩
    · exact ⟨(v e).1,by rw [(v e).2];decide⟩
  · intro x e t
    have l : bucket x < 3 := level_lt _
    have v := s.covers x e
    have u := (s.valid _ l v.1).2
    have g := atTime_le E u.symm v.2
    rcases (show bucket x = 1 ∨ bucket x = 2 by omega) with b|b
    · rw [b] at v g
      exact ⟨(earlier_left E v.1 h.2.2).1,(earlier_left E v.1 h.2.2).2.trans g⟩
    · rw [b] at v g
      exact ⟨(earlier_right E h.2.1 v.1).1,(earlier_right E h.2.1 v.1).2.trans g⟩

end

/-! A query returns the time, target and source on the same lane. The safety margin excludes an empty tournament from all due proposals, including when there are no sources. -/
section
open Tournament
variable {z : Lane} {P Q : Targets} {K : Grid ℕ} {q : ℕ × ℕ}
variable {E : ℤ} {h : ℕ} {c₀ : ℕ × ℕ}

abbrev Edge := ℕ × ℕ
abbrev Ticket := Bool × ℤ × Edge

def offer (E : ℤ) (n : ℕ) (z : Lane) : Ticket :=
  let a := lead E (z.1 0).1
  (a.1,atTime E a.2,a.2.1,winner n (z.2 a.2.1))

def due (h : ℕ) (a : Ticket) : Bool := a.1 && decide (a.2.1 ≤ 2*(h:ℤ))

def Margin (d h : ℕ) (E : ℤ) (P : Targets) :=
  ∀ j < 2^d, 2*(h:ℤ) < E-(P j).2

def ready (n d : ℕ) (P : Targets) (K : Grid ℕ) (e : Edge) :=
  e.1 < 2^d ∧ e.2 < n ∧ 0 < level (P e.1).1 ∧ 0 < K e.1 e.2

def appointment (E : ℤ) (P : Targets) (K : Grid ℕ) (e : Edge) :=
  doubled (E-((P e.1).2+(K e.1 e.2:ℤ))) (level (P e.1).1)

theorem due_iff {a : Ticket} :
    due h a = true ↔ a.1 = true ∧ a.2.1 ≤ 2*(h:ℤ) := by simp [due]

theorem Tracks.bounds (u : Tracks n d P K z) (v : ready n d P K c₀) :
    (offer E n z).1 = true ∧ (offer E n z).2.1 ≤ appointment E P K c₀ := by
  have a := ((u.globalTree.panel.first E).minimum (encode P z.2 c₀.1)
    ⟨c₀.1,by simp [Seg.region,v.1],rfl⟩ v.2.2.1)
  have l := (((u.trees _ v.1).le_iff (z.2 c₀.1 1)).mp le_rfl) c₀.2 v.2.1
  refine ⟨a.1,a.2.trans ?_⟩
  change doubled (E - ((P c₀.1).2 + (z.2 c₀.1 1:ℤ))) (level (P c₀.1).1) ≤ _
  unfold appointment doubled
  split_ifs <;> omega

theorem Tracks.real (u : Tracks n d P K z) (m : Margin d h E P)
    (b : due h (offer E n z) = true) :
    ready n d P K (offer E n z).2.2 ∧
      appointment E P K (offer E n z).2.2 = (offer E n z).2.1 := by
  obtain ⟨b,r⟩ := due_iff.mp b
  obtain ⟨⟨j,a,s⟩,l⟩ := (u.globalTree.panel.first E).present b
  have g : j < 2^d := by simpa [Seg.region] using a
  rw [offer,← s] at r ⊢
  rw [← s] at l
  have v : 0 < z.2 j 1 := by
    change doubled (E-((P j).2 + (z.2 j 1:ℤ))) (level (P j).1) ≤ _ at r
    specialize m j g
    unfold doubled at r
    split at r <;> omega
  have f := u.trees j g
  have p : 0 < n := by
    by_contra! t
    exact v.not_ge ((f.le_iff 0).mpr fun i e => by omega)
  obtain ⟨i,w⟩ := f.winner_ok p
  change ready n d P K (j,winner n (z.2 j)) ∧
    appointment E P K (j,winner n (z.2 j)) = atTime E (encode P z.2 j)
  refine ⟨⟨g,i,l,w.symm ▸ v⟩,?_⟩
  simp only [appointment,w]
  rfl

end

/-! A pair of independent directed banks. Only the earlier proposal is consumed, so a stop from one bank cannot cause a missed future contact in the other. -/
section
variable {h : ℕ} {b b' : Bool}

section

abbrev Twin (A : Type) := A × A
abbrev Shape := ℕ × ℕ × ℕ
abbrev Plan := ℤ × Twin Shape
abbrev Banks := Twin Lane
abbrev Keys := Twin (Grid ℕ)
abbrev Clocks := Twin Targets
abbrev Addr := Bool × Edge

def side {A : Type} (x : Twin A) (b : Bool) := if b then x.1 else x.2
def changeSide {A : Type} (x : Twin A) (b : Bool) (v : A) : Twin A :=
  if b then (v,x.2) else (x.1,v)

@[simp] theorem same_side {A : Type} (x : Twin A) (v : A) :
    side (changeSide x b v) b = v := by cases b <;> rfl
theorem other_side {A : Type} (x : Twin A) (v : A) (e : b' ≠ b) :
    side (changeSide x b v) b' = side x b' := by
  cases b <;> cases b' <;> first | rfl | contradiction

def sources (u : Plan) (b : Bool) := (side u.2 b).1
def depth (u : Plan) (b : Bool) := (side u.2 b).2.1
def width (u : Plan) (b : Bool) := (side u.2 b).2.2
def Sized (u : Plan) := ∀ b, width u b = 2^depth u b
def Both (u : Plan) (P : Clocks) (K : Keys) (z : Banks) :=
  ∀ b, Tracks (sources u b) (depth u b) (side P b) (side K b) (side z b)
def Room (u : Plan) (P : Clocks) (h : ℕ) :=
  ∀ b, Margin (depth u b) h u.1 (side P b)
def registered (u : Plan) (P : Clocks) (K : Keys) (e : Addr) :=
  ready (sources u e.1) (depth u e.1) (side P e.1) (side K e.1) e.2
def alarm (u : Plan) (P : Clocks) (K : Keys) (e : Addr) :=
  appointment u.1 (side P e.1) (side K e.1) e.2

def proposal (u : Plan) (z : Banks) (b : Bool) :=
  offer u.1 (sources u b) (side z b)
def precedes (a b : Ticket) :=
  if a.1 then if b.1 then decide (a.2.1 ≤ b.2.1) else true else false
def bestSide (u : Plan) (z : Banks) :=
  precedes (proposal u z true) (proposal u z false)
def winning (u : Plan) (z : Banks) := proposal u z (bestSide u z)
def point (u : Plan) (z : Banks) : Addr := (bestSide u z,(winning u z).2.2)

theorem precedes_min {q : Bool → Ticket} (l : (q b).1 = true) :
    (q (precedes (q true) (q false))).1 = true ∧
    (q (precedes (q true) (q false))).2.1 ≤ (q b).2.1 := by
  unfold precedes
  cases b <;> simp only [l,↓reduceIte]
  · split
    · by_cases e : (q true).2.1 ≤ (q false).2.1 <;> simp [*]
    · exact ⟨l,le_rfl⟩
  · split
    · by_cases e : (q true).2.1 ≤ (q false).2.1
      · simp [*]
      · simp [*,le_of_not_ge e]
    · exact ⟨l,le_rfl⟩

variable {u : Plan} {z : Banks} {P : Clocks} {K : Keys} {x y : Addr}

theorem Both.bounds (v : Both u P K z) (l : registered u P K x) :
    (winning u z).1 = true ∧ (winning u z).2.1 ≤ alarm u P K x := by
  have r := (v x.1).bounds (E:=u.1) l
  have s := precedes_min (q:=proposal u z) (b:=x.1) r.1
  exact ⟨s.1,s.2.trans r.2⟩

theorem Both.real (v : Both u P K z) (m : Room u P h) (g : due h (winning u z) = true) :
    registered u P K (point u z) ∧ alarm u P K (point u z) = (winning u z).2.1 :=
  (v (bestSide u z)).real (m _) g

end

/-! Deleting a proposal updates one source tournament, one target path, and nothing on the opposite side. All surviving appointments retain both their time and identity. -/
section
variable {u : Plan} {z : Banks} {P : Clocks} {K : Keys} {x y : Addr}

def score (K : Keys) (x : Addr) := side K x.1 x.2.1 x.2.2
def eraseKey (K : Keys) (x : Addr) : Keys :=
  changeSide K x.1 (setKey (side K x.1) x.2.1 x.2.2 0)
def discard (u : Plan) (z : Banks) (x : Addr) : Banks :=
  changeSide z x.1
    (put (sources u x.1) (depth u x.1) (side z x.1) x.2.1 x.2.2 0)
def inside (u : Plan) (x : Addr) :=
  x.2.1 < 2^depth u x.1 ∧ x.2.2 < sources u x.1

theorem Both.discard (v : Both u P K z) (a : inside u x) :
    Both u P (eraseKey K x) (Alarm.discard u z x) := by
  intro b
  by_cases e : b = x.1
  · subst b
    rw [eraseKey,Alarm.discard,same_side,same_side]
    exact (v _).put a.2
  rw [eraseKey,Alarm.discard,other_side _ _ e,other_side _ _ e]
  exact v _

theorem registered_iff : registered u P K x ↔
    inside u x ∧ 0 < level (side P x.1 x.2.1).1 ∧ 0 < score K x := by
  unfold registered ready inside score
  tauto

@[simp] theorem erase_self : score (eraseKey K x) x = 0 := by simp [score,eraseKey,setKey]

theorem erase_other (a : y ≠ x) : score (eraseKey K x) y = score K y := by
  unfold score eraseKey
  by_cases r : y.1 = x.1
  · rw [r,same_side,setKey]
    by_cases l : y.2.1 = x.2.1
    · have t : y.2.2 ≠ x.2.2 := fun e => a (Prod.ext r (Prod.ext l e))
      rw [l,store_same,store_other _ _ t]
    rw [store_other _ _ l]
  rw [other_side _ _ r]

theorem erase_registered :
    registered u P (eraseKey K x) y ↔ y ≠ x ∧ registered u P K y := by
  rw [registered_iff,registered_iff]
  by_cases v : y = x
  · subst y;simp
  simp [erase_other v,v]

theorem erase_alarm (a : y ≠ x) :
    alarm u P (eraseKey K x) y = alarm u P K y := by
  unfold alarm appointment
  rw [show side (eraseKey K x) y.1 y.2.1 y.2.2 = _ from erase_other (K:=K) a]
  rfl

/-! Count positive registrations, including the ones at stationary targets. Deleting a due proposal always decreases this count by one. The finite counting set and potential are for the proof only. -/
section
open scoped Classical

def capacity (u : Plan) := 2*((width u true + width u false)*
  (sources u true + sources u false))

def space (u : Plan) : Finset Addr :=
  univ ×ˢ (Finset.range (2^depth u true + 2^depth u false) ×ˢ
    Finset.range (sources u true + sources u false))

def stock (u : Plan) (K : Keys) : Finset Addr :=
  (space u).filter (fun x => inside u x ∧ 0 < score K x)

theorem inside.space (e : inside u x) : x ∈ Alarm.space u := by
  rw [Alarm.space,mem_product,mem_product,mem_range,mem_range]
  refine ⟨mem_univ _,?_⟩
  unfold inside at e
  cases a : x.1 <;> rw [a] at e
  · exact ⟨e.1.trans_le (Nat.le_add_left _ _),e.2.trans_le (Nat.le_add_left _ _)⟩
  · exact ⟨e.1.trans_le (Nat.le_add_right _ _),e.2.trans_le (Nat.le_add_right _ _)⟩

@[simp] theorem mem_stock :
    x ∈ stock u K ↔ inside u x ∧ 0 < score K x := by
  rw [stock,mem_filter]
  exact ⟨And.right,fun v => ⟨v.1.space,v⟩⟩

theorem registered.member (e : registered u P K x) : x ∈ stock u K := by
  obtain ⟨a,_,g⟩ := registered_iff.mp e
  exact mem_stock.mpr ⟨a,g⟩

theorem stock_drop :
    stock u (eraseKey K x) = (stock u K).erase x := by
  ext y
  rw [mem_erase,mem_stock,mem_stock]
  by_cases h : y = x
  · subst y;simp
  simp [erase_other h,h]

theorem registered.drop (e : registered u P K x) :
    (stock u (eraseKey K x)).card + 1 = (stock u K).card := by
  rw [stock_drop,card_erase_add_one e.member]

theorem stock_bound (e : Sized u) : (stock u K).card ≤ capacity u := by
  apply (card_filter_le _ _).trans
  simp [capacity,space,e true,e false]

@[simp] theorem stock_empty : stock u (fun _ _ => 0,fun _ _ => 0) = ∅ := by
  ext y;cases a : y.1 <;> simp [score,side,a]

end

end

end

end NR53.Alarm
