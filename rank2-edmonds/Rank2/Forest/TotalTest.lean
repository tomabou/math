import Rank2.Forest.Label

/-! Totalized independent tests. In case of failure the saved input
is passed on with a null label. Success retains only the returned label. -/
set_option autoImplicit false
noncomputable section
namespace Rank2.Forest
open Code Run
open scoped Classical
variable {I J K : Type} {A : Wire} [Field K] [DecidableEq K]
    {g : Gauge K} {a : A K} {w h : ℕ}
    {P : J → Prop} {f : Select A J}

def Flow.attempt (f : Select A J) : Select A (Option J) :=
  fun D B _ k => .seq (.pair .arg .snd)
    (f (Both D A) B (k none) (fun i => .seq .fst (k (some i))))

def Sure (P : J → Prop) (z : Option J) := ∃ j, z = some j ∧ P j

theorem Selects.attempt (hf : Selects g f a P w h) :
    Selects g f.attempt a (Sure P) w h := by
  intro D B no k x
  obtain ⟨i,y,b,⟨⟨hp,_⟩,hb⟩,hf⟩ :=
    hf (Both D A) B (k none) (fun j => .seq .fst (k (some j))) (x,a)
  refine ⟨some i,a,b,⟨⟨⟨i,rfl,hp⟩,rfl⟩,hb⟩,?_⟩
  simpa only [Flow.attempt,Code.run,Run.bind,Run.pure,zero_add,Nat.zero_max] using hf

variable [Fintype I] {V : I → Type} {F : ∀ i, Select A (V i)}
    {U : ∀ i, V i → Prop} {v : I → ℕ}

def Flow.assured (f : ∀ i, Select A (V i)) : Select A (∀ i, V i) :=
  (Flow.collect fun i => (f i).attempt).bind fun r =>
    if hr : ∀ i, (r i).isSome then Flow.label (fun i => (r i).get (hr i)) else Flow.fail

theorem Selects.assured (hf : ∀ i, Selects g (F i) a (U i) (v i) h) :
    Selects g (Flow.assured F) a (fun r => ∀ i, U i (r i)) (∑ i, v i) h := by
  have hs := Selects.collect (F:=fun i => (F i).attempt) (U:=fun i => Sure (U i))
    (v:=v) fun i => (hf i).attempt
  unfold Flow.assured
  refine (hs.bind (v:=0) (b:=0) ?_).weaken (by simp) (by omega)
  intro r hr
  have ha (i) : (r i).isSome := by
    obtain ⟨y,hy,_⟩ := hr i
    simp [hy]
  rw [dite_eq_left ha]
  refine label (fun i => ?_)
  obtain ⟨y,hy,hu⟩ := hr i
  simpa [hy] using hu

end Rank2.Forest
