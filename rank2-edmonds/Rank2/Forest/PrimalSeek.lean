import Rank2.Forest.PrimalMode

/-! Extract the final, masked point from the deletion loop and transfer
its exact rank from the compressed pencil to the original one. -/
set_option autoImplicit false
noncomputable section
namespace Rank2.Primal
open Matrix Run Code Pencil Compress Polynomial Assembly Recovery Extension

variable {K L : Type} [Field K] [Field L] {n p m d w v i j k b h C G : ℕ}
    {a : Data n p m K} {B : Basic m K} {s : Support m} {g : Gauge K}
    {x t : Fin m → K} {full : Bool}
attribute [local irreducible] Pencil.rank

theorem Kept.eq (h : Kept full a s) : Pencil.rank a s = Pencil.rank a (Support.all m) := by
  cases full
  · exact h
  · exact (show Optimal a s from h).1

def Selected (full : Bool) (a : Data n p m K) (s : Support m) (x : Fin m → K) :=
  Kept full a s ∧ numeric a (Support.all m) x = Pencil.rank a s ∧
    (∀ i, x i ≠ 0 ↔ s i = true)

theorem at_mask (a : Data n p m K) (s : Support m) (x : Fin m → K) :
    atPoint a (Support.all m) (masked s x) = atPoint a s x := by
  rw [atPoint_formula,atPoint_formula]
  have h : masked (Support.all m) (masked s x) = masked s x := by
    funext i
    simp [masked,Support.all]
  rw [h]

theorem Selected.at (hs : Selected full a s x) : atPoint a s x = atPoint a (Support.all m) x := by
  have hx : masked s x = x := by
    funext i
    by_cases hi : s i = true
    · simp [masked,hi]
    · simp [masked,hi,not_ne_iff.mp (fun he => hi ((hs.2.2 i).mp he))]
  rw [← at_mask, hx]

theorem select (ho : Optimal a s) (hn : numeric a s x = Pencil.rank a s) :
    Selected true a s (masked s x) := by
  refine ⟨ho,?_,fun i => ?_⟩
  · rw [numeric,at_mask]; exact hn
  · by_cases hi : s i = true
    · simp [masked,hi,ho.nonzero (RingHom.id K) x hn i hi]
    · simp [masked,hi]

theorem recover_rank (ha : Universal (base a) (u a) (Pencil.v a) i B)
    (hn : numeric (instanceOf B) s x = Pencil.rank (instanceOf B) s) :
    numeric a s x = Pencil.rank a s := by
  have he : 2*m + numeric a s x = i + numeric (instanceOf B) s x := by
    rw [numeric_eq,numeric,atPoint_formula,Nat.mul_comm 2,← line_size]
    exact ha K (RingHom.id K) _
  rw [hn, ← shifted_rank ha] at he
  exact Nat.add_left_cancel he

variable [DecidableEq K] {P Q H : ℕ[X]} {q u : Pass d m} {f : Inspect m}
    {z : Fin d → K} {w' : ℕ}

abbrev Named (m : ℕ) := Both (Mask m) (Point m)

def retain (d m : ℕ) : Code (Round d m) (Named m) :=
  .pair (.seq .snd (.seq .snd .fst))
    (.seq (.pair .fst (.pair (.seq .snd (.seq .snd .fst))
        (.seq .snd (.seq .snd (.seq .snd .snd))))) (.tab maskedValue))

theorem retain_ok (ht : Stage.Bounded g h t) (A : Instance m K)
    (r : ℕ) (s : Support m) (z : Fin d → K) :
    Meets ((retain d m).run (height g) (A,r,s,z,t)) (s,masked s t) (m*7) 2 ∧
      Stage.Bounded g (h+2) (masked s t) := by
  have hu : Meets ((.pair .fst (.pair (.seq .snd (.seq .snd .fst))
        (.seq .snd (.seq .snd (.seq .snd .snd)))) : Code (Round d m) (Query m)).run
        (height g) (A,r,s,z,t)) (A,s,t) 0 0 := ⟨rfl,le_rfl,le_rfl⟩
  have hv : Meets ((.seq .snd (.seq .snd .fst) : Code (Round d m) (Mask m)).run
        (height g) (A,r,s,z,t)) s 0 0 := ⟨rfl,le_rfl,le_rfl⟩
  have hw := Code.tab_meets (fun i => (masked_ok (a := A) ht i s).1)
  rw [Fintype.card_fin] at hw
  exact ⟨(pair_meets hv (seq_meets hu hw)).weaken (by omega) (by omega),
    fun i => (masked_ok (a := A) ht i s).2⟩

def actual (x : Fin m → K) : Support m := fun i => decide (x i ≠ 0)

def activate (m : ℕ) : Code (Named m) (Named m) :=
  .pair (.tab fun i => .cond (.isZero (.atIdx .snd i)) (.flag false) (.flag true)) .snd

theorem activate_ok (s : Support m) (x : Fin m → K) :
    Meets ((activate m).run (height g) (s,x)) (actual x,x) (m*7) 0 := by
  have hu : Meets ((.snd : Code (Named m) _).run (height g) (s,x)) x 0 0 :=
    ⟨rfl,le_rfl,le_rfl⟩
  have hv (i : Fin m) :
      Meets ((.cond (.isZero (.atIdx .snd i)) (.flag false) (.flag true) :
        Code (Named m) Flag).run (height g) (s,x)) (actual x i) 5 0 := by
    by_cases hi : x i = 0 <;>
      simp [actual,hi,Meets,Code.run,atIdx,Run.bind,Run.pure,Run.step]
  have ht := Code.tab_meets hv
  rw [Fintype.card_fin] at ht
  exact (pair_meets ht hu).weaken (by omega) le_rfl

theorem selected_of_run (hs : Kept full a s) (hn : numeric a s x = Pencil.rank a s) :
    Selected full a (actual (masked s x)) (masked s x) := by
  cases full
  · let t := masked s x
    have he : numeric a (Support.all m) t = Pencil.rank a (Support.all m) := by
      rw [numeric,at_mask]
      exact hn.trans hs.eq
    have h₁ : masked (actual t) t = t := by
      funext i
      by_cases hi : t i = 0 <;> simp [actual,masked,hi]
    have h₂ : numeric a (actual t) t = Pencil.rank a (Support.all m) := by
      rw [numeric,← at_mask,h₁];exact he
    have h₃ : Pencil.rank a (actual t) = Pencil.rank a (Support.all m) :=
      le_antisymm (rank_mono a (Support.le_all _))
        (h₂.ge.trans (numeric_le _ _ _))
    exact ⟨h₃,he.trans h₃.symm,fun i => by simp [actual]⟩
  · have hu := select hs hn
    have he : actual (masked s x) = s := by
      funext i
      simp [actual, hu.2.2 i]
    rw [he];exact hu

def seek (full : Bool) (q u : Pass d m) (f : Inspect m) : Code (Request d m) (Named m) :=
  (launch q f).seq ((Code.loop (attempt (execute u f)) (todo full m)).seq ((retain d m).seq (activate m)))

def seekW (full : Bool) (m w w' v : ℕ) := answerW full m w w' v + m*14
def seekH (P Q H : ℕ[X]) (m d G b : ℕ) :=
  answerH P Q H m d G b + spanH Q m d (b+5) (2+increment P (b+5) d m) + 2

theorem seek_ok (full : Bool) (hq : Stage.Achieves q (2*m) 0 w P) (hu : Stage.Achieves u 2 0 w' Q)
    (hh : Envelopes Q H) (hf : Inspects f v G)
    (hB : B.Small g b) (hz : Stage.Alphabet g (b+5) z)
    (ha : Universal (base a) (Pencil.u a) (Pencil.v a) i B) :
    ∃ s x, Meets ((seek full q u f).run (height g) (z,B.buf)) (s,x)
      (seekW full m w w' v) (seekH P Q H m d G b) ∧
      Stage.Bounded g (seekH P Q H m d G b) x ∧ Selected full a s x := by
  have hl : [].length (α := Fin m) + (todo full m).length ≤ m := by cases full <;> simp [todo]
  obtain ⟨x,hx,hc⟩ := launch_ok hq hf hB hz Q
  obtain ⟨y,hy,hc'⟩ := deletions hu hf hh (format_ok hB).2 hz (todo full m) hl hc
  obtain ⟨_,hr,hs,_,ht,hn,hp⟩ := hc'
  obtain ⟨ha',hb'⟩ := retain_ok ht y.1 y.2.1 y.2.2.1 y.2.2.2.1
  refine ⟨_,_,(seq_meets hx (seq_meets hy (seq_meets ha' (activate_ok _ _)))).weaken ?_ ?_,hb'.mono ?_,?_⟩
  · unfold seekW answerW; omega
  · unfold seekH answerH; omega
  · have hml := Nat.mul_le_mul_right (increment Q (b+5) d m) hl
    rw [List.length_append,List.length_reverse]
    rw [Nat.add_comm] at hl hml
    unfold seekH spanH;omega
  · apply selected_of_run _ (recover_rank ha hn)
    cases full
    · have h₀ := shifted_rank ha y.2.2.1
      have h₁ := shifted_rank ha (Support.all m)
      change Pencil.rank a y.2.2.1 = Pencil.rank a (Support.all m)
      exact Nat.add_left_cancel (h₀.trans ((congrArg (i + ·) (hs.trans hr)).trans h₁.symm))
    · simp only [todo,ite_true,List.append_nil,List.reverse_reverse,hr] at hp
      rw [hp]
      exact (first_of_instance ha (Pencil.first_fold _)).optimal

end Rank2.Primal

