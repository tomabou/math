import NR53.Duel

/-! Each comparison either identifies a new class with the anchor
or returns a valid pivot. Gamma is the first attempted label. -/
set_option autoImplicit false
noncomputable section
namespace NR53.Buffered.Duel
open Finset UMP.Root
variable {F : Type} [Field F] [DecidableEq F]
variable {d : Test F} {i j a b n : ℕ}

section

abbrev Temp := Mem Bool × Bool × ℕ × ℕ

def blank : Temp := (fun _ => false,false,0,0)
def slot (d : Test F) (i : ℕ) := if i = 0 then gamma d else i - 1
def base (d : Test F) := top d (alpha d)
def partner (d : Test F) (j : ℕ) :=
  if diff d (alpha d) j then alpha d else gamma d

def second (d : Test F) (j : ℕ) :=
  lead (height d) (wedge (ray d (alpha d)) (ray d j) (base d))

def need (d : Test F) (s : Temp) (j : ℕ) :=
  !s.2.1 && live d j && !s.1 (key d j)

def judge (d : Test F) (s : Temp) (j y : ℕ) : Temp :=
  if y < height d then (s.1,true,j,y)
  else (store s.1 (key d j) true,false,0,0)

def attempt (d : Test F) (s : Temp) (j : ℕ) : Temp :=
  if need d s j then judge d s j (second d j) else s

def trials (d : Test F) := scan blank (fun i s => attempt d s (slot d i))

def Win (d : Test F) (i j a b : ℕ) :=
  i < width d ∧ j < width d ∧ Cross (f d) (g d) i j ∧
    Lex (data d) (height d) a b i j

structure Traced (d : Test F) (n : ℕ) (s : Temp) : Prop where
  sound : Marked (height d) (width d) (data d) (key d) (alpha d) s.1
  hit : s.2.1 = true → Win d (partner d s.2.2.1) s.2.2.1 (base d) s.2.2.2
  miss : s.2.1 ≠ true → ∀ i < n, InPlay d (slot d i) → s.1 (key d (slot d i)) = true

variable {s : Temp}

theorem win (e : Accurate d) (h : Open d) (t : Traced d i s) (off : s.2.1 ≠ true)
    (use : InPlay d (slot d i)) (lt : second d (slot d i) < height d) :
    Win d (partner d (slot d i)) (slot d i) (base d) (second d (slot d i)) := by
  have q : Lex (data d) (height d) (base d) (second d (slot d i)) (alpha d) (slot d i) :=
    ⟨h.first.2.1,lt,e.row _ h.first.1,rfl⟩
  rw [partner]
  split
  next ok => exact ⟨h.first.1,use.1,diff_iff.mp ok,q⟩
  next no =>
    have k : ¬ Cross (f d) (g d) (alpha d) (slot d i) := mt diff_iff.mpr no
    have pos : 0 < i := by
      by_contra! w
      rw [Nat.eq_zero_of_le_zero w] at k
      exact k h.pair
    have marked := t.miss off 0 pos h.next
    have same := t.sound _ h.next.1 marked
    refine ⟨h.next.1,use.1,?_,q.replace same⟩
    intro z
    exact tied_rows use.2.2 k (fun c => c.flip z) h.pair

theorem need_iff :
    need d s j = true ↔ s.2.1 ≠ true ∧ live d j = true ∧ s.1 (key d j) ≠ true := by
  simp [need,and_assoc]

theorem slot_bound (h : Open d) (b : i < width d+1) : slot d i < width d := by
  unfold slot; split
  · exact h.next.1
  · omega

theorem progress (e : Accurate d) (h : Open d) (t : Traced d i s) (b : i < width d+1) :
    Traced d (i+1) (attempt d s (slot d i)) := by
  let j := slot d i
  have l := slot_bound h b
  rw [attempt]
  split
  next yes =>
    obtain ⟨off,lv,_⟩ := need_iff.mp yes
    have use : InPlay d j := ⟨l,live_iff.mp lv⟩
    rw [judge]
    split
    next hit => exact ⟨t.sound,fun _ => win e h t off use hit,fun z => (z rfl).elim⟩
    next no =>
      have u := use.2.1
      rw [e.row _ use.1] at u
      have v := h.first.2.1
      rw [e.row _ h.first.1] at v
      have nz : ray d (alpha d) (base d) ≠ 0 := by rw [base,e.row _ h.first.1];exact lead_hit v
      have same := (same_of_miss u nz no).symm
      refine ⟨t.sound.extend e.known l same,fun q => (Bool.false_ne_true q).elim,?_⟩
      intro _ k z p
      change store s.1 (key d j) true (key d (slot d k)) = true
      by_cases eq : key d (slot d k) = key d j
      · rw [eq,store_same]
      rw [store_other _ _ eq]
      exact t.miss off k (by have : k ≠ i := fun v => eq (v ▸ rfl);omega) p
  next no =>
    refine ⟨t.sound,t.hit,?_⟩
    intro off k z p
    rcases Nat.eq_or_lt_of_le (Nat.le_of_lt_succ z) with rfl|l
    · by_contra bad
      exact no (need_iff.mpr ⟨off,live_iff.mpr p.2,bad⟩)
    · exact t.miss off k l p

theorem trace (e : Accurate d) (h : Open d) (u : n ≤ width d+1) : Traced d n (trials d n) := by
  induction n with
  | zero => exact ⟨fun _ _ v => (Bool.false_ne_true v).elim,
      fun v => (Bool.false_ne_true v).elim,by simp⟩
  | succ n ih => exact progress e h (ih (by omega)) u

theorem Traced.closed (t : Traced d (width d+1) s) (e : Accurate d) (u : s.2.1 ≠ true) :
    ¬ Eligible d := by
  rintro ⟨i,j,a,b,k⟩
  obtain ⟨x,y⟩ := k.both e
  have same (v : ℕ) (p : InPlay d v) : Same (height d) (ray d v) (ray d (alpha d)) := by
    have z : slot d (v+1) = v := by simp [slot]
    have w := t.miss u (v+1) (Nat.succ_lt_succ p.1) (z.symm ▸ p)
    rw [z] at w
    exact t.sound _ p.1 w
  exact k.2.2.2.2.2 (((same i x).trans (same j y).symm).zero k.2.2.2.1 k.2.2.2.2.1)

end

/-! An independent test of both two-by-two minors, with a concrete
positive witness or a universal negative answer, and a persistent partition. -/
section

abbrev Decision := Mem ℕ × Bool × (ℕ × ℕ) × ℕ × ℕ

def decideAt (d : Test F) (s : Temp) : Decision :=
  let j := s.2.2.1
  (paint (width d) (key d) s.1 (alpha d),s.2.1,(partner d j,j),base d,s.2.2.2)

def no (d : Test F) : Decision := (key d,false,(0,0),0,0)

def result (d : Test F) : Decision :=
  if gamma d < width d then decideAt d (trials d (width d+1)) else no d

structure Checks (d : Test F) (z : Decision) : Prop where
  known : Faithful (height d) (width d) (data d) z.1
  yes : z.2.1 = true → Win d z.2.2.1.1 z.2.2.1.2 z.2.2.2.1 z.2.2.2.2
  absent : z.2.1 ≠ true → ¬ Eligible d

theorem answer (e : Accurate d) : Checks d (result d) := by
  rw [result]
  split
  next h =>
    have v := opened h
    have t := trace e v (le_refl (width d+1))
    exact ⟨t.sound.recolor e.known v.first.1,t.hit,fun n => t.closed e n⟩
  next h => exact ⟨e.known,fun v => (Bool.false_ne_true v).elim,fun _ z => h (z.opened e)⟩

def rate (d : Test F) := ((height d:ℝ)+1)*((data d).1+1:ℝ)

def bill (d : Test F) (s : Temp) (j : ℕ) : ℝ :=
  if need d s j then rate d else 1

def balance (d : Test F) (s : Temp) :=
  ((leftOver (width d) (key d) s.1).card:ℝ)+(if s.2.1 then (0:ℝ) else 1)

def spent (d : Test F) (n : ℕ) :=
  ∑ i ∈ range n, bill d (trials d i) (slot d i)

def total (d : Test F) :=
  (width d:ℝ)+1 + if gamma d < width d then spent d (width d+1) else 0

omit [Field F] [DecidableEq F] in
theorem rate_pos (d : Test F) : 1 ≤ rate d :=
  one_le_mul_of_one_le_of_one_le (by simp) (by simp)

theorem bill_pos (d : Test F) (s : Temp) (j : ℕ) : 1 ≤ bill d s j := by
  unfold bill; split
  · exact rate_pos d
  · exact le_rfl

theorem spent_nonneg (d : Test F) (n : ℕ) : 0 ≤ spent d n :=
  sum_nonneg fun _ _ => zero_le_one.trans (bill_pos _ _ _)

theorem total_le (d : Test F) : (width d:ℝ)+1 ≤ total d := by
  apply le_add_of_nonneg_right
  split
  · exact spent_nonneg _ _
  · exact le_rfl

theorem money (s : Temp) (v : j < width d) :
    bill d s j + balance d (attempt d s j) * rate d ≤ 1 + balance d s * rate d := by
  have pos := rate_pos d
  rw [attempt,bill]
  split
  next yes =>
    obtain ⟨off,_,old⟩ := need_iff.mp yes
    have drop : ((leftOver (width d) (key d) (store s.1 (key d j) true)).card:ℝ)+1 ≤
        (leftOver (width d) (key d) s.1).card := by exact_mod_cast left_drop v old
    rw [judge,balance,balance]
    split
    · simp only [↓reduceIte]; linarith
    · simp only [Bool.false_eq_true,↓reduceIte]
      nlinarith [mul_le_mul_of_nonneg_right drop (zero_le_one.trans pos)]
  · exact le_rfl

theorem accounting (o : Open d) (v : n ≤ width d+1) :
    spent d n + balance d (trials d n) * rate d ≤
      n + ((names (width d) (key d)).card+1:ℝ)*rate d := by
  induction n with
  | zero =>
    simp only [spent,range_zero,sum_empty,zero_add,trials,scan,balance,blank,
      Bool.false_eq_true,↓reduceIte,Nat.cast_zero]
    exact mul_le_mul_of_nonneg_right
      (add_le_add_left (Nat.cast_le.mpr (left_bound _ _ _)) _) (zero_le_one.trans (rate_pos _))
  | succ n ih =>
    have a := money (trials d n) (slot_bound o v)
    have b := ih (by omega)
    have z : spent d (n+1) = spent d n + bill d (trials d n) (slot d n) := sum_range_succ _ _
    have u : trials d (n+1) = attempt d (trials d n) (slot d n) := rfl
    rw [u,z,Nat.cast_succ]
    linarith

abbrev room (d : Test F) := (names (width d) (key d)).card
abbrev unused (d : Test F) := (names (width d) (result d).1).card

theorem never_more (d : Test F) : unused d ≤ room d := by
  apply card_le_card
  intro i u
  obtain ⟨j,mem,rfl⟩ := mem_image.mp u
  have self : key d j.val ∈ names (width d) (key d) := mem_image.mpr ⟨j,mem,rfl⟩
  rw [result]
  split
  next ok =>
    simp only [decideAt,paint,tab,j.isLt,↓reduceIte]
    split
    · exact mem_image.mpr ⟨⟨_,(opened ok).first.1⟩,mem_univ _,rfl⟩
    · exact self
  · exact self

theorem amortized (d : Test F) {R : ℝ} (cap : rate d ≤ R) :
    total d + (unused d:ℝ)*R ≤ 2*((width d:ℝ)+1) + ((room d:ℝ)+2)*R := by
  have pos := rate_pos d
  have lb : (unused d:ℝ) ≤ room d := Nat.cast_le.mpr (never_more d)
  suffices z : total d + (unused d:ℝ)*rate d ≤
      2*((width d:ℝ)+1) + ((room d:ℝ)+2)*rate d by
    nlinarith [mul_nonneg (sub_nonneg.mpr lb) (sub_nonneg.mpr cap)]
  rw [total]
  split
  next h =>
    have t := accounting (opened h) (le_refl (width d+1))
    rw [Nat.cast_succ] at t
    have l : (unused d:ℝ) ≤ balance d (trials d (width d+1))+1 := by
      unfold unused
      rw [result,ite_eq_left h]
      apply le_trans (b := ((leftOver (width d) (key d) (trials d (width d+1)).1).card:ℝ)+1)
      · exact_mod_cast paint_bound (width d) (key d) (trials d (width d+1)).1 (alpha d)
      unfold balance
      split <;> linarith
    unfold room
    nlinarith [mul_le_mul_of_nonneg_right l (zero_le_one.trans pos)]
  · nlinarith [Nat.cast_nonneg (α := ℝ) (width d),mul_le_mul_of_nonneg_right lb (zero_le_one.trans pos)]

end

end NR53.Buffered.Duel
