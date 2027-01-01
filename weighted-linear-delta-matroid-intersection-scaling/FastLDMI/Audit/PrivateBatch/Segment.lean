import FastLDMI.Audit.PrivateBatch.Count
import FastLDMI.Audit.CellOrigin.Isolated

/-! # Identifying the two array walks inside an exchange -/

open LDMI Matrix
namespace FastLDMI.Audit.PrivateBatch
open CellOrigin CellOrigin.Isolated Arbor Unroll Tier Tier.Install Replay Polar
noncomputable section

variable {V K A B : Type} [DecidableEq V] [Field K] {k : ℕ}


structure Site (V K : Type) where
  key : MM.Seed
  matrix : Matrix V V K
  labels : List (Event V K)
  initial : Stripe V K
  len : ℕ
  script : Fin len → Event V K
  actions : Fin len → Action V K

namespace Site
variable (d : Axis V) (x : Site V K)

def sweep := Thaw.restore x.key d x.labels

def advance (t : Matrix V V K) :=
  Pulse.steps x.initial (Replay.Code.perform d x.script x.actions t) x.len le_rfl

def segment := privateRun d x.matrix (sweep d x) (advance d x)

def rowMap := (advance d x (sweep d x x.matrix).val).val.m

end Site

/-- This observation identifies a contiguous piece of the actual tape and
certifies the difference of the two running times from its routing map. -/
def Found (d : Axis V) (K : Type) [Field K] (q : Trace A) (p : Pulse A) : Prop :=
  q.val = p.val ∧ ∃ (s : Site V K) (l r : List Piece),
    q.items = l ++ (s.segment d).items ++ r ∧
    q.time + (4*d.len^2 + 5*apart d (s.rowMap d)) = p.time + (8*d.len+3)

variable {d : Axis V}

private theorem next_items (q : Trace A) (f : A → Trace B) :
    (q >>= f).items = q.items ++ [.single .jump] ++ (f q.val).items := rfl

theorem Found.prepend (p : Pulse A) {f : A → Trace B} {g : A → Pulse B}
    (h : ∀ a, Found d K (f a) (g a)) :
    Found d K (paid p >>= f) (p >>= g) := by
  simp only [Found,next_val,paid_val,next_items,next_time,paid_time,Pulse.bind_val,
    Pulse.bind_time]
  obtain ⟨e,s,l,r,t,j⟩ := h p.val
  refine ⟨e,s,(paid p).items ++ [.single .jump] ++ l,r,?_,?_⟩
  · rw [t]
    simp only [List.append_assoc]
  · omega

theorem Found.post {q : Trace A} {p : Pulse A}
    (h : Found d K q p) {f : A → Trace B} {g : A → Pulse B}
    (k : ∀ a, (f a).val = (g a).val ∧ (f a).time = (g a).time) :
    Found d K (q >>= f) (p >>= g) := by
  obtain ⟨e,s,l,r,t,j⟩ := h
  simp only [Found,next_val,next_items,next_time,Pulse.bind_val,Pulse.bind_time,e]
  refine ⟨(k _).1,s,l,r ++ [.single .jump] ++ (f p.val).items,?_,?_⟩
  · rw [t]
    simp only [List.append_assoc]
  · rw [(k p.val).2]
    omega

theorem at_site (v : Axis V) (x : Site V K) :
    Found v K (x.segment v) (do
      let t ← x.sweep v x.matrix
      let Z ← (do
        let z ← x.advance v t
        Replay.Code.render v z t)
      Pulse.join Z x.matrix) := by
  let F := x.sweep v
  let G := x.advance v
  let A := x.matrix
  let X := (F A).val
  let Y := (G X).val
  have b := reconcile v A X Y
  refine ⟨?_,x,[],[],by simp,?_⟩
  · simp only [Site.segment,privateRun,next_val,paid_val,scalar_val,Pulse.bind_val,
      (copy_exact v x.matrix).1,(paint_exact _ _ _).1]
  · change (privateRun v A F G).time + (4*v.len^2 + 5*apart v Y.m) =
      (do
        let t ← F A
        let Z ← (do
          let z ← G t
          Replay.Code.render v z t)
        Pulse.join Z A).time + _
    simp only [privateRun,next_time,paid_val,paid_time,scalar_val,scalar_time,
      Pulse.bind_time,(copy_exact v A).1,Pulse.join]
    dsimp only [Y,X] at b ⊢
    omega

theorem at_replay (v : Axis V) (T : MM.Kernels) (s : Fin k → Event V K)
    (Y : Stripe V K) (a : Fin k → Action V K) (y : List (Event V K)) (A : Matrix V V K) :
    Found v K (Isolated.replay v T s Y a y A) (Reframe.replay v T s Y a y A) := by
  unfold Isolated.replay Reframe.replay
  apply Found.prepend
  intro b
  exact at_site v ⟨b,A,y,Y,k,s,a⟩


end
end FastLDMI.Audit.PrivateBatch
