import Rank2.Forest.Collected

/-! Save an arbitrary register tuple by reference across a labelled
computation. No array materialization or scalar operation occurs. -/
set_option autoImplicit false
noncomputable section
namespace Rank2.Forest
open Code Run

variable {A B D : Wire} {I : Type*} {V : I → Wire} {K : Type} [Field K] [DecidableEq K]
    {g : Gauge K} {a : A K} {f : Flow A V} {h w : ℕ}

def Flow.save (p : Code A D) (f : Flow A V) : Flow A (fun i => Both D (V i)) :=
  fun U B no k =>
    .seq (.pair (.pair .fst (.seq .snd p)) .snd)
      (f (Both U D) B (.seq .fst no)
        (fun i => .seq (.pair (.seq .fst .fst) (.pair (.seq .fst .snd) .snd)) (k i)))

def Flow.retain (f : Flow A V) : Flow A (fun i => Both A (V i)) := f.save .arg

theorem Flows.save {P : ∀ i, V i K → ℕ → Prop} {p : Code A D} {d : D K}
    (hf : Flows g f a P h) (hp : Meets (p.run (height g) a) d 0 0) :
    Flows g (f.save p) a (fun i y t => y.1 = d ∧ P i y.2 t) h := by
  intro U B no k x
  let l := fun i : I => Code.seq
    (.pair (.seq .fst .fst) (.pair (.seq .fst .snd) .snd) :
      Code (Both (Both U D) (V i)) (Both U (Both D (V i)))) (k i)
  obtain ⟨i,y,t,hi,he⟩ := hf (Both U D) B (.seq .fst no) l (x,d)
  have hs : Meets (Code.snd.run (height g) (x,a)) a 0 0 := ⟨rfl,le_rfl,le_rfl⟩
  have ht : Meets (Code.fst.run (height g) (x,a)) x 0 0 := ⟨rfl,le_rfl,le_rfl⟩
  have ha := pair_meets (pair_meets ht (seq_meets hs hp)) hs
  have hb : Meets (((.pair (.seq .fst .fst) (.pair (.seq .fst .snd) .snd) :
      Code (Both (Both U D) (V i)) (Both U (Both D (V i))))).run (height g) ((x,d),y))
      (x,d,y) 0 0 := ⟨rfl,le_rfl,le_rfl⟩
  exact ⟨i,(d,y),t,⟨rfl,hi⟩,((Before.exact _ ha).trans
    (he.trans (Before.exact _ hb))).weaken (by omega) (by omega)⟩

theorem Arrives.save {P : ∀ i, V i K → Prop} {p : Code A D} {d : D K}
    (hf : Arrives g f a P w h) (hp : Meets (p.run (height g) a) d 0 0) :
    Arrives g (f.save p) a (fun i y => y.1 = d ∧ P i y.2) w h :=
  (Flows.save hf hp).change fun _ _ _ h => ⟨⟨h.1,h.2.1⟩,h.2.2⟩

theorem Arrives.retain {P : ∀ i, V i K → Prop} (hf : Arrives g f a P w h) :
    Arrives g f.retain a (fun i y => y.1 = a ∧ P i y.2) w h :=
  hf.save (p := .arg) ⟨rfl,le_rfl,le_rfl⟩

end Rank2.Forest
