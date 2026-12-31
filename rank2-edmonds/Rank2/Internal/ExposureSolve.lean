import Rank2.Internal.Fresh

/-! Combine numerical exposure, the unrestricted shifted solve and
the bounded-size obstruction search. -/
set_option autoImplicit false
noncomputable section
namespace Rank2.Internal.Sack
open Cut Polynomial Transfer Pencil

variable {K : Type} [Field K] [DecidableEq K] {m d h w j i L : ℕ}
    {a : Left m K} {b : Right m K} {C S : Mid m K}
    {g : Gauge K} {z : Fin d → K} {P Q T J : ℕ[X]} {q : Pool d m}
    {o : Fin m} {D : Inspect (Focus d m) m} {v : Fin 3 → Fin m} {u : Fin m → K}
    {E : Star.Kit d m L} {F : Star.Fee} {f : Exposer d m}

def evaluate (E : Star.Kit d m L) : Code (Candidate d m) (Face m) :=
  .seq (.pair (.seq (.seq .fst .fst) .snd) (.seq .snd .fst))
    (Dense.loaded E.square E.invert)

def evalW (m : ℕ) (F : Star.Fee) := Dense.pointW m F.square F.invert
def evalH (F : Star.Fee) (h : ℕ) := Dense.pointH F.N F.G F.U h

theorem evaluate_ok (hE : E.Valid F) (ha : Low g h (Instance m) (a,C,b))
    (h₂ : 2 ≤ h) (hz : Fin d → K) (hu : Stage.Bounded g h u)
    (hr : Resolves C (scales u) S) (v : Fin 3 → Fin m) :
    Cost g (evaluate E) (candidate hz a C b u v) (Surface.point a C S b)
      (evalW m F) (evalH F h) := by
  have hl := Peek.fst (A := DenseRaw d m) (B := Emergence m)
    g (normalized hz a C b) (u,v)
  have hv := Peek.snd (A := DenseRaw d m) (B := Emergence m)
    g (normalized hz a C b) (u,v)
  have hm := Dense.loaded_ok hE.square hE.invert (by rw [Read.ax_card]; exact hE.rows)
    ha.1 ha.2.1 ha.2.2 hu h₂ hr
  exact ((((hl.left.right.cost ha).pair (hv.left.cost (h := h) hu))).seq hm).weaken
    (by unfold evalW; omega) (by simp only [evalH,Dense.pointH,Dense.fullH,max_self]; omega)

omit [DecidableEq K] in
theorem regularity (hu : Exposure a C b (u,v)) :
    ∃ S, Resolves C (scales u) S ∧
      (a*S*b = 0 → Ready (moveL C S a) (advance C S) (moveR C S b) v) := by
  rcases hu with h|⟨S,hr,_,hv⟩
  · exact ⟨_,of_regular h.1,fun hz => (h.2 hz).elim⟩
  · exact ⟨S,hr,fun _ => hv⟩

def finish (hm : 5 ≤ m) (hd : 6 ≤ d) (o : Fin m) (q : Pool d m)
    (D : Inspect (Focus d m) m) (E : Star.Kit d m L) (f : Exposer d m) : RawSolver d m :=
  .keep f (.keep (evaluate E) (fresh hm hd o q D))

def finishW (m w j i : ℕ) (F : Star.Fee) :=
  i + (evalW m F + translateW m (movedW m w j))
def finishH (P Q T : ℕ[X]) (F : Star.Fee) (m h d : ℕ) :=
  let r := T.eval (h+d+m)
  let b := evalH F (h+r)
  max r (max b (translateH b (movedH P Q m b d)))

theorem finish_ok (hm : 5 ≤ m) (hd : 6 ≤ d) (ho : o.val = 0)
    (he : Expose.Reveal) (hq : Library q w P) (hD : FocusCorrect D j Q)
    (hE : E.Valid F) (hf : ExposeCorrect f i T)
    (hJ : ∀ h, finishH P Q T F m h d ≤ J.eval (h+d+m)) :
    IrregularCorrect true (finish hm hd o q D E f) (finishW m w j i F) J := by
  intro K _ _ g h z a C b hi hn hx hv
  obtain ⟨⟨u,v⟩,hc,hu⟩ := hf K g h z a C b hi hn hx hv
  obtain ⟨S,hr,hs⟩ := regularity hu
  let r := T.eval (h+d+m)
  have hy := hi.low.mono (Nat.le_add_right h r)
  have ht := hc.low.mono (Nat.le_add_left r h)
  have h₂ := hi.bound.trans (Nat.le_add_right h r)
  have hm' := evaluate_ok hE hy.1.2 h₂ z ht.1 hr v
  have hH : h+r ≤ evalH F (h+r) := by simp only [evalH,Dense.pointH,Dense.fullH]; omega
  have hz : Stage.Alphabet g (evalH F (h+r)) z := ⟨hi.symbols,(hy.mono hH).1.1⟩
  have hd' := fresh_ok hm hd ho he hq hD hz (h₂.trans hH) hm'.low (ht.mono hH).1 hr hs hv
  exact (Checks.keep hc (Checks.keep hm' hd')).finish.weaken le_rfl (hJ h)

end Rank2.Internal.Sack
