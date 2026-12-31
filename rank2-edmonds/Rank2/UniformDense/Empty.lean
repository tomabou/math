import Rank2.UniformDense.Block
import Rank2.Dense.Table

/-! Empty-side case. Build two zero grids once; the eventual m slots
share those handles. This handles both n=0 and p=0 in linear time even
when m(n+p) is much larger. -/
set_option autoImplicit false
namespace Rank2.UniformDense
variable {α β : Type} {w w' b b' n k r : ℕ}
open Audit.Dense
variable {K : Type} [Field K] {g : Gauge K} {m p : ℕ}
variable {h h' : K → ℕ}

def zeroGrid (h : K → ℕ) (n p : ℕ) : Run (Grid K n p) :=
  fill fun _ => fill fun _ => zero h

def emptyPair (h : K → ℕ) (n p : ℕ) : Run (Pair K n p) :=
  pass (zeroGrid h n 2) fun c =>
  pass (zeroGrid h 2 p) fun d =>
    .step (c,d) 4

def repeated (h : K → ℕ) (n p m : ℕ) : Run (Vector (Pair K n p) m) :=
  pass (emptyPair h n p) fun z =>
    fill fun _ => .step z 2

def emptyW (n p : ℕ) := fillW n (fillW 2 2)+4+(fillW 2 (fillW p 2)+4+4)

def repeatW (n p m : ℕ) := emptyW n p + 4 + fillW m 2

theorem zeroGrid_ok (g : Gauge K) (n p : ℕ) :
    Post (zeroGrid (height g) n p) (fillW n (fillW p 2)) 2 (fun x => block x=0) := by
  have hs : Post (zero (height g)) 2 2 (fun x => x=0) :=
    ⟨rfl,le_rfl,height_zero g⟩
  have ht := fill_ok fun _ : Fin n => fill_ok fun _ : Fin p => hs
  exact ht.imp fun _ h => Matrix.ext h

theorem emptyPair_ok (g : Gauge K) (n p : ℕ) :
    Post (emptyPair (height g) n p) (emptyW n p) 2
      (fun z => block z.1=0 ∧ block z.2=0) := by
  unfold emptyPair emptyW
  apply Post.mono (b:=max 2 (max 2 0)) _ le_rfl le_rfl
  apply (zeroGrid_ok g n 2).pass
  intro x hx
  apply (zeroGrid_ok g 2 p).pass
  intro y hy
  exact ⟨⟨hx,hy⟩,le_rfl,le_rfl⟩

theorem repeat_ok (g : Gauge K) (b : ℕ) (a : Buffers n p m K) (h₀ : n=0 ∨ p=0) :
    Post (repeated (height g) n p m) (repeatW n p m) (ceiling b)
      (fun v => Proper g (ceiling b) a (fun i => panels (v.get i))) := by
  unfold repeated repeatW
  apply Post.mono (b:=max 2 0) _ le_rfl (by unfold ceiling;omega)
  apply (emptyPair_ok g n p).pass
  rintro z ⟨hx,hy⟩
  have hs : Post (.step z 2) 2 0 (fun x => x=z) := ⟨rfl,le_rfl,le_rfl⟩
  apply (fill_ok fun _ : Fin m => hs).imp
  intro v hv i
  change Pieces _ _ _ (panels (v.get i))
  rw [hv i,panels,hx,hy]
  have hq : height g 0 ≤ ceiling b := (height_zero g).trans (by unfold ceiling;omega)
  refine ⟨?_,fun _ _ => hq,fun _ _ => hq⟩
  apply Matrix.ext
  intro j k
  have := j.isLt
  have := k.isLt
  omega

theorem repeat_same (n p m : ℕ) :
    Same (repeated h n p m) (repeated h' n p m) := by
  have hz (u v : ℕ) : Same (zeroGrid h u v) (zeroGrid h' u v) :=
    fill_same fun _ => fill_same fun _ => ⟨rfl,rfl⟩
  unfold repeated emptyPair
  exact ((hz n 2).pass fun x => (hz 2 p).pass fun _ => Same.refl _).pass fun _ => Same.refl _

theorem repeat_linear (n p m : ℕ) : repeatW n p m ≤ 120*extent n p m := by
  unfold repeatW emptyW fillW extent
  omega

end Rank2.UniformDense
