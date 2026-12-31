import Rank2.PivotLocal.Mask

/-! Prepare one compressed, masked pencil and transfer state. Execute a chain of local walks and return its assignment. -/
set_option autoImplicit false
set_option exponentiation.threshold 10000
noncomputable section
namespace Rank2.PivotLocal
open Large Matrix Finset Module Run Code Scheme Transfer Pencil Polynomial

variable {d n p m s f w H H' G b h k a t : ℕ}
  {K : Type} [Field K] [DecidableEq K] {g : Gauge K} {v₀ : Data n p m K}
  {z : Fin d → K} {x y x' : Fin m → K} {D D' : Scene n p m K}
  {P : ℕ[X]} {c : Rig s f w H G H'} {q : Local.Improve.Step d n p m}
  {S : Support m} {N : ℕ}

open Large.Batch
variable {i j count cost : ℕ} {W : Walk d n p m} {price : ℕ → ℕ}

def enter (e : Scheme N w H G) (d n p m : ℕ) :
    Code (SearchInput d n p m) (Board d n p m) :=
  .pair .fst (.pair (.seq .snd (.seq .snd .snd))
    ((Masking.stack d n p m).seq (Evaluate.code e n p (active (Support.all m)))))

theorem enter_ok (e : Scheme N w H G)
    (hi : Fintype.card (Fin n) ≤ N) (hj : Fintype.card (Fin p) ≤ N)
    (hm : Fintype.card (Line m) ≤ N) (hv : InputBound g b v₀)
    (hx : Stage.Bounded g b x) (hb : 2 ≤ b) (z : Fin d → K) (S : Support m) :
    ∃ D, State (Masking.restrict v₀ S) x D ∧
      Meets ((enter e d n p m).run (height g) (z,v₀,S,x)) (z,x,D.data)
        (38*w) (2 + roof N H G b 12) := by
  obtain ⟨a,Q,hQ,_,h₂⟩ := Evaluate.code_ok e (Masking.input hv hb S) hx hb
    (Support.all m) hi hj hm
  have h₁ := Masking.stack_ok z v₀ S x g e.pos hi hj hm
  have hz : Meets ((Code.fst : Code (SearchInput d n p m) _).run (height g)
      (z,v₀,S,x)) z 0 0 := ⟨rfl,le_rfl,le_rfl⟩
  have ht : Meets ((Code.snd.seq (.seq .snd .snd) : Code (SearchInput d n p m) _).run
      (height g) (z,v₀,S,x)) x 0 0 := ⟨rfl,le_rfl,le_rfl⟩
  have hw := e.area
  exact ⟨_,⟨a,Q,hQ,rfl⟩,(pair_meets hz (pair_meets ht (seq_meets h₁ h₂))).weaken
    (by omega) (by omega)⟩

def search (e : Scheme N w H G) (W : Walk d n p m) : Stage d n p m :=
  (enter e d n p m).seq (W.seq (.seq .snd .fst))

def allowance (count b : ℕ) := b+2+count*((b+2)+3)
def heightLimit (N H G count : ℕ) (price : ℕ → ℕ) (b h : ℕ) :=
  2 + roof N H G (h+(b+2)) 12 + price (h+allowance count b)

theorem search_ok (e : Scheme N w H G)
    (hi : Fintype.card (Fin n) ≤ N) (hj : Fintype.card (Fin p) ≤ N)
    (hm : Fintype.card (Line m) ≤ N)
    (hw : Rapid d n p m i j count cost price W) (hv : InputBound g b v₀)
    (hx : Stage.Bounded g h x) (hz : Stage.Alphabet g b z) (hS : Stage.Close v₀ S x i) :
    ∃ y, Meets ((search e W).run (height g) (z,v₀,S,x)) y (38*w+cost)
        (heightLimit N H G count price b h) ∧
      Stage.Bounded g (h+allowance count b) y ∧ Stage.Close v₀ S y j := by
  have hb : b ≤ h+(b+2) := by omega
  have ha : InputBound g (h+(b+2)) v₀ :=
    ⟨hv.1.mono hb,hv.2.1.mono hb,hv.2.2.mono hb⟩
  have hv' : InputBound g (b+2) v₀ :=
    ⟨hv.1.mono (by omega),hv.2.1.mono (by omega),hv.2.2.mono (by omega)⟩
  have ht : Stage.Bounded g (h+(b+2)) x := fun l => (hx l).trans (by omega)
  obtain ⟨D,hD,h₀⟩ := enter_ok e hi hj hm ha ht (by omega) z S
  have hz' := Meeting.alphabet hz (Nat.le_add_right b 2)
  have hh : h+count*(b+2+3) ≤ h+allowance count b := by unfold allowance; omega
  obtain ⟨y,E,hy,_,hc,h₁⟩ := hw K g (b+2) h _ z (Masking.restrict v₀ S) x D hD
    (Masking.input hv' (by omega) S) hx hz' (by omega) hh ((Masking.close_iff ..).mp hS)
  have h₂ : Meets ((Code.snd.seq .fst : Code (Board d n p m) _).run (height g)
      (z,y,E.data)) y 0 0 := ⟨rfl,le_rfl,le_rfl⟩
  exact ⟨y,(seq_meets h₀ (seq_meets h₁ h₂)).weaken (by omega)
    (by unfold heightLimit;omega),fun l => (hy l).trans hh,(Masking.close_iff ..).mpr hc⟩

end Rank2.PivotLocal
