import NR53.InitLabPeriodChoice
import NR53.OrielAxes
import NR53.FlipNames
import NR53.KiteResolve
import NR53.InitLabPeriodTerminals

/-! Each real tag maps to its two leg addresses. A virtual tag uses the axis number and its recorded pin. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR53.Branched.Rescan.Period.Mark
open Finset Ordinary Wedge Wedge.Recover Substitute.Pool Recovery.Extract
variable {F : Type} [Field F] [DecidableEq F] {I : Type*} {T : I → ℝ}
  {m n i j r : ℕ} {l v : Answer} {b : Mem Bool} {u : Mem ℕ}
  {e : ↥(chosen r l.2) → Fin n} {x : Fin n}

abbrev Route := (ℕ × ℕ) × Mem ℕ × Mem ℕ × Mem ℕ

def left (a : Route) (k : ℕ) :=
  if k < a.1.1 then a.2.1 k else k - a.1.1

def right (a : Route) (k : ℕ) :=
  if k < a.1.1 then a.2.2.1 (a.2.1 k) else a.2.2.2 (k - a.1.1)

def atoms (m n : ℕ) (a : Route) (k : Fin (m+n)) : Set (Fin n) :=
  {x | left a k.val = x.val ∨ right a k.val = x.val}

def step (a : Route) (b : Mem Bool) (k : ℕ) (v : Mem Bool) : Mem Bool :=
  if b k then store (store v (left a k) true) (right a k) true else v

def spread (a : Route) (b : Mem Bool) := scan noneChosen (step a b)

theorem spread_spec (a : Route) (b : Mem Bool) (n i : ℕ) :
    spread a b n i = true ↔ ∃ k < n, b k = true ∧ (left a k = i ∨ right a k = i) := by
  induction n with
  | zero => simp [spread,scan,noneChosen]
  | succ n ih =>
    change step a b n (spread a b n) i = true ↔ _
    rw [Nat.exists_lt_succ_right]
    by_cases e : b n = true
    · by_cases r : right a n = i
      · simp [step,e,r]
      · simp only [step,e,ite_true,store_other _ _ (Ne.symm r)]
        by_cases l : left a n = i
        · simp [l]
        · rw [store_other _ _ (Ne.symm l)]
          simp [l,r,ih]
    · simp [step,e,ih]

/-! Identify the live mask with the axes explained by the recovered leaf selection. -/
theorem axes (a : Route) (b : Mem Bool) (x : Fin n) :
    spread a b (m+n) x.val = true ↔ x ∈ chosenAxes (atoms m n a) (chosen (m+n) b) := by
  rw [spread_spec]
  constructor
  · rintro ⟨k,z,h,s⟩
    exact ⟨⟨k,z⟩,chosen_iff.mpr h,s⟩
  · rintro ⟨k,h,s⟩
    exact ⟨k.val,k.isLt,chosen_iff.mp h,s⟩

def live (a : Route) (b : Mem Bool) := spread a b (a.1.1+a.1.2)

theorem paid_live (a : I → Route) (b : I → Mem Bool) (h : Budget T)
    (g : ∀ i, (((a i).1.1 + (a i).1.2 : ℕ) : ℝ) ≤ T i) :
    Paid F (fun i => (a i,b i)) (fun i => live (a i) (b i)) T := by
  have p := Fixed.var (F:=F) (X:=Route × Mem Bool)
  have z := Fixed.var (F:=F) (X:=((Route × Mem Bool) × ℕ) × Mem Bool)
  have r := z.fst.fst.fst
  have k := z.fst.snd
  have l := (k.lt r.fst.fst).by_test (r.snd.fst.get k) (k.dec r.fst.fst)
  have y := (k.lt r.fst.fst).by_test (r.snd.snd.fst.get (r.snd.fst.get k))
    (r.snd.snd.snd.get (k.dec r.fst.fst))
  have f := (z.fst.fst.snd.get k).branch ((z.snd.put l (.bit true)).put y (.bit true)) z.snd
  exact (p.fst.fst.fst.inc p.fst.fst.snd).payScan (Fixed.bit false).empty f _ h g

/-! Decode the actual support of each key at the bottom of the upper forest. -/
section
variable {S : Selection r} {a : Layout m S n} {d : Addr}
  {j₀ i₀ : Fin n} {k : Fin m} {root : Fin n → Fin n}
  {π : Fin n → ℤ} {U : Set (Fin n)}
open scoped Classical

def route (m n : ℕ) (d : Addr) (u : Mem ℕ) : Route :=
  ((m,n),d.1,d.2.1,u)

def legs (a : Layout m S n) (k : Fin m) : Set (Fin n) :=
  {a.leg (k,false),a.leg (k,true)}

theorem in_legs {i : Fin n} :
    i ∈ legs a k ↔ ∃ b, a.leg (k,b) = i := by
  simp only [legs,Set.mem_insert_iff,Set.mem_singleton_iff]
  constructor
  · rintro (rfl|rfl)
    · exact ⟨false,rfl⟩
    · exact ⟨true,rfl⟩
  · rintro ⟨_|_,rfl⟩ <;> simp

theorem legs_unique (e : x ∈ legs a k) {t : Fin m} (h : x ∈ legs a t) : k = t := by
  obtain ⟨j,rfl⟩ := in_legs.mp e
  obtain ⟨b,s⟩ := in_legs.mp h
  exact congrArg Prod.fst (a.pair s.symm)

theorem place_real (s : Names a d) (k : Fin m) :
    atoms m n (route m n d u) (k.castAdd n) = legs a k := by
  ext i
  simp only [atoms,Set.mem_ofPred_eq,left,right,route,Fin.val_castAdd,
    k.isLt,ite_true,legs,Set.mem_insert_iff,Set.mem_singleton_iff]
  rw [s.other,s.tip,Fin.val_inj,Fin.val_inj]
  exact or_congr eq_comm eq_comm

theorem place_virtual (g : ∀ i : Fin n, u i.val = (root i).val) (i : Fin n) :
    atoms m n (route m n d u) (Virtual.tag m i) = {i,root i} := by
  ext z
  simp only [atoms,Set.mem_ofPred_eq,left,right,route,Virtual.tag,
    ite_eq_right (show ¬m+i.val < m by omega),Nat.add_sub_cancel_left,g,
    Set.mem_insert_iff,Set.mem_singleton_iff,Fin.val_inj]
  exact or_congr eq_comm eq_comm

/-! Store each real ID at both of its physical addresses with a pair of single-cell writes. -/
def save (d : Addr) (i : ℕ) (f : Mem ℕ) :=
  store (store f (d.1 i) i) (d.2.1 (d.1 i)) i

def reverseIndex (d : Addr) := scan (fun _ => 0) (save d)

theorem reverse_spec (s : Names a d) (e : x ∈ legs a k) (h : k.val < i) (l : i ≤ m) :
    reverseIndex d i x.val = k.val := by
  induction i with
  | zero => omega
  | succ i ih =>
    let t : Fin m := ⟨i,l⟩
    change save d i (reverseIndex d i) x.val = _
    unfold save
    rw [show d.2.1 (d.1 i) = _ from s.other t,show d.1 i = _ from s.tip t]
    by_cases g : x = a.leg (t,true)
    · rw [g] at e
      have v := legs_unique e (show a.leg (t,true) ∈ legs a t from in_legs.mpr ⟨_,rfl⟩)
      rw [g,store_same,v]
    rw [store_other _ _ (mt Fin.ext g)]
    by_cases q : x = a.leg (t,false)
    · rw [q] at e
      have v := legs_unique e (show a.leg (t,false) ∈ legs a t from in_legs.mpr ⟨_,rfl⟩)
      rw [q,store_same,v]
    rw [store_other _ _ (mt Fin.ext q)]
    apply ih _ (Nat.le_of_succ_le l)
    have o : k ≠ t := by
      intro a'
      rw [a'] at e
      exact (show x ∈ legs a t from e).elim q g
    have : k.val ≠ i := fun t' => o (Fin.ext t')
    omega

theorem paid_reverse (x : I → Addr × ℕ) (h : Budget T)
    (g : ∀ i, ((x i).2:ℝ) ≤ T i) :
    Paid F x (fun i => reverseIndex (x i).1 (x i).2) T := by
  have p := Fixed.var (F:=F) (X:=Addr × ℕ)
  have z := Fixed.var (F:=F) (X:=((Addr × ℕ) × ℕ) × Mem ℕ)
  have r := z.fst.fst.fst
  have k := z.fst.snd
  have b := r.fst.get k
  exact p.snd.payScan (Fixed.num 0).empty ((z.snd.put b k).put (r.snd.fst.get b) k) _ h g

/-! Assign each exposed pair its original ID. The role only occurs in the mathematical certificate, while the operational lookup uses reverseIndex. -/
def IsPair (a : Layout m S n) (root : Fin n → Fin n) (U : Set (Fin n))
    (j : Fin n) (k : Fin m) :=
  j ∉ U ∧ root j = j ∧ legs a k = {i | root i = j}

def color (a : Layout m S n) (root : Fin n → Fin n) (U : Set (Fin n)) (π : Fin n → ℤ) :
    Palette n m where
  keys := {
    owner := Fin.addCases (motive:=fun _ => Fin n)
      (fun k : Fin m => root (a.leg (k,false))) (fun i : Fin n => i)
    fee := Fin.addCases (motive:=fun _ => ℤ)
      (fun k : Fin m => π (a.leg (k,false)) + π (a.leg (k,true)))
      (fun i : Fin n => π i + π (root i)) }
  role := fun j => if h : ∃ k, IsPair a root U j k then some h.choose else none
  virtual := by
    intro i
    rw [show Virtual.tag m i = Fin.natAdd m i from rfl]
    simp

theorem IsPair.here (y : IsPair a root U j₀ k) : j₀ ∈ legs a k := by
  rw [y.2.2]
  exact y.2.1

theorem color_spec :
    (color a root U π).role j₀ = some k ↔ IsPair a root U j₀ k := by
  simp only [color]
  split
  next h =>
    rw [Option.some.injEq]
    exact ⟨fun e => e ▸ h.choose_spec,fun e => legs_unique (IsPair.here h.choose_spec) e.here⟩
  next h => exact iff_of_false (by simp) (fun e => h ⟨k,e⟩)

theorem lookup (s : Names a d) (h : (color a root U π).role j₀ = some k) :
    reverseIndex d m j₀.val = k.val := reverse_spec s (color_spec.mp h).here k.isLt le_rfl

theorem exposure (s : Names a d) (h : (color a root U π).role j₀ = some k) :
    atoms m n (route m n d u) (k.castAdd n) = {i | root i = j₀} :=
  (place_real s _).trans (color_spec.mp h).2.2

/-! At every genuine pair the sum of the two bottom prices is independent of the choice of pin. Virtual fees use the recorded pin of their own axis. -/
theorem fees (e : (color a root U π).role j₀ = some k) (h : root i₀ = j₀) (g : i₀ ≠ j₀) :
    (color a root U π).keys.owner (k.castAdd n) = j₀ ∧
      (color a root U π).keys.fee (k.castAdd n) = π i₀ + π j₀ := by
  obtain ⟨_,y,s⟩ := color_spec.mp e
  simp only [color,Fin.addCases_left]
  constructor
  · show a.leg (k,false) ∈ {i | root i = j₀}
    rw [← s]
    exact in_legs.mpr ⟨_,rfl⟩
  have t : i₀ ∈ legs a k := by rw [s];exact h
  have z : j₀ ∈ legs a k := by rw [s];exact y
  simp only [legs,Set.mem_insert_iff,Set.mem_singleton_iff] at t z
  rcases t with t|t <;> rcases z with z|z
  · exact (g (t.trans z.symm)).elim
  · rw [t,z]
  · rw [t,z,add_comm]
  · exact (g (t.trans z.symm)).elim

theorem honors (a : Layout m S n) (U : Set (Fin n)) (π : Fin n → ℤ)
    (h : root i₀ = j₀) (g : i₀ ≠ j₀) : (color a root U π).honors π i₀ j₀ := by
  unfold Palette.honors
  cases e : (color a root U π).role j₀ with
  | some k => exact fees e h g
  | none =>
    change (color a root U π).keys.fee (Fin.natAdd m i₀) = _
    simp [color,h]

end

end NR53.Branched.Rescan.Period.Mark
