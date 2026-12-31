import Rank2.Large.Tuning

/-! One compiled numerical test for each independent set and each target denominator. -/
set_option autoImplicit false
set_option exponentiation.threshold 10000
noncomputable section
namespace Rank2.Large.Batch
open Matrix Finset Module Run Code Scheme Polynomial Transfer Pencil

variable {d m n p r G b h : ℕ} {I J K : Type} [Field K] [DecidableEq K]
  [Fintype I] [Online.Address I] [Fintype J] [Online.Address J] [DecidableEq I] [DecidableEq J]
  {R Z : ℕ[X]} {g : Gauge K} {z : Fin d → K} {t : Fin m → K}
  {D : Instance m I J K} {S W : Finset (Fin m)}
  {L : Matrix I (Line m) K} {u : Resources d m r G R Z} {a : Named m r}
  {v₀ : Data n p m K} {s : Support m} {P : Matrix (Fin p) (Fin n) K}
  {J' : Type} [Fintype J'] [Online.Address J'] [DecidableEq J'] {T : Instance m I J' K}
  {E : Matrix a.F I K} {x y t' : Fin m → K}
  {N w H : ℕ} {k : Scheme N w H G}
  {V : Wire} {ξ : V K}


namespace Requests
abbrev Input (m : ℕ) (I J J' : Type) := Both (Original m I J) (Tuning.Input m I J')

def zero (m : ℕ) : Code V (Point m) := .tab fun _ => .lit false
def work (m w : ℕ) := m*3+43*w

def request (k : Scheme N w H G) (a : Named m r) (I J J' : Type) [Fintype I] [Online.Address I] [Fintype J'] [Online.Address J'] :
    Checks r → Code (Input m I J J') (Merge.Base m 2)
  | .inl i =>
    Contact.three (T := Code _ _)
      (.pair (zero m) (.seq .fst (Secondary.pole m I J)))
      (.pair (.seq .snd .snd) (.seq .snd (Tuning.prior k m I J')))
      (.pair (.seq .snd .snd) (.seq .snd (Tuning.post k m I J'))) i
  | .inr j => .pair (zero m) (.seq .fst
      ((ClaimIndex.chosen a j).route fun F => Secondary.correction k F I J))

structure Computed (g : Gauge K) (m w h : ℕ) (p : Code V (Merge.Base m 2))
    (x : V K) (A : Merge.Base m 2 K) : Prop where
  data : Merge.Bounded g h A
  run : Meets (p.run (height g) x) A (work m w) h

omit [DecidableEq I] [DecidableEq J] [DecidableEq J'] [Fintype J] [Online.Address J] in
theorem result (k : Scheme N w H G) (ha : a.Valid D.L S)
    (hd : D.Small g b) (ht : T.Small g b)
    (hi : Fintype.card I ≤ N) (hj : Fintype.card J' ≤ N) (hm : Fintype.card (Line m) ≤ N)
    (hb : 2 ≤ b) (hx : Stage.Bounded g b x) (hr : regular T.C (scales x)) :
    ∃ e Q, ∃ Y : Inverses a I K, Elim.Pivot (T.value x) e Q ∧
      (∀ j, Y j * pick D.L (a.claim j) = 1) ∧
      ∀ i, Computed g m w (roof N H G b 43) (request k a I J J' i)
        (D.data,T.data,x) (tests D T x Q a Y i) := by
  obtain ⟨e,Q,hQ,h₁,h₂⟩ := Tuning.compiled k ht hi hj hm hb hx hr
  choose Y hY _ hC using fun j => Secondary.correction_ok k hd hi hm (ha.claim j)
  refine ⟨e,Q,Y,hQ,hY,?_⟩
  let ξ : Input m I J J' K := (D.data,T.data,x)
  let H₀ := roof N H G b 43
  have hb' : b ≤ H₀ := roof_mono N H G b (Nat.zero_le 43)
  have hz : Meets ((zero m).run (height g) ξ) (0 : Fin m → K) (m*3) H₀ := by
    refine (Code.tab_meets (w := 1) (b := 2) ?_).weaken (by simp) (hb.trans hb')
    intro i
    exact ⟨rfl,le_rfl,height_zero g⟩
  have hzero : Stage.Bounded g H₀ (0 : Fin m → K) :=
    fun _ => (height_zero g).trans (hb.trans hb')
  have ht' : Meets ((Code.snd : Code (Input m I J J') _).run (height g) ξ)
      (T.data,x) 0 0 := ⟨rfl,le_rfl,le_rfl⟩
  have hd' : Meets ((Code.fst : Code (Input m I J J') _).run (height g) ξ)
      D.data 0 0 := ⟨rfl,le_rfl,le_rfl⟩
  have hx' : Meets (((Code.snd.seq .snd) : Code (Input m I J J') _).run (height g) ξ) x 0 0 :=
    ⟨rfl,le_rfl,le_rfl⟩
  have hxb : Stage.Bounded g H₀ x := fun j => (hx j).trans hb'
  rintro (i|j)
  · simp only [tests,request,Contact.tests,Contact.three]
    split
    · have he := ((Secondary.reads k hd).2.1.atMost (Nat.zero_le 43)).expr
      exact ⟨⟨hzero,he.2⟩,(pair_meets hz (Code.seq_meets hd' he.1)).weaken
        (by unfold work; omega) (by omega)⟩
    · split
      · have he := (h₁.atMost (by decide : 10 ≤ 43)).expr
        exact ⟨⟨hxb,he.2⟩,(pair_meets hx' (Code.seq_meets ht' he.1)).weaken
          (by unfold work; omega) (by omega)⟩
      · have he := h₂.expr
        exact ⟨⟨hxb,he.2⟩,(pair_meets hx' (Code.seq_meets ht' he.1)).weaken
          (by unfold work; omega) (by omega)⟩
  · have he := ((hC j).atMost (by decide : 6 ≤ 43)).expr
    have hl := ClaimIndex.chosen_ok k hm a j (height g) (W := Original m I J) D.data
    have hw := hl.route (f := fun F => Secondary.correction k F I J) (hC j).expr.1
    have hh : roof N H G b 6 ≤ H₀ := roof_mono _ _ _ _ (by decide : 6 ≤ 43)
    exact ⟨⟨hzero,he.2⟩,(pair_meets hz (Code.seq_meets hd' hw)).weaken
      (by unfold work; omega) (by omega)⟩

end Requests
end Rank2.Large.Batch
