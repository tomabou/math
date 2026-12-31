import Rank2.Process.Chain
import Rank2.Large.Side

/-! A field-dependent calculation with a single charged branch label,
lifting the result into a larger continuation. -/
set_option autoImplicit false
noncomputable section
namespace Rank2.Local
open Forest Run
variable {A B C W : Wire} {K : Type} [Field K] [DecidableEq K] {g : Gauge K}
    {I J : Type*} {V : I → Wire} {U : J → Wire}
    {x : A K} {y : B K} {z : C K}
    {p : Flow A V} {q : Flow B U} {P P' : ∀ i, V i K → ℝ → Prop}
    {Q : ∀ j, U j K → ℝ → Prop} {w b h t : ℕ} {r s : ℝ}

def relay {L : Type} (p : Large.Flow A B L) (f : L → I) :
    Flow A (fun _ : I => B) :=
  fun _ _ _ k => p.compile fun i => k (f i)

theorem Pays.relay {L : Type} {p : Large.Flow A B L} {j : L}
    {P : I → B K → ℝ → Prop} {f : L → I}
    (hp : Large.Flow.Holds p (height g) x y j w h) (hi : P (f j) y w) :
    Pays g (Local.relay p f) x P h := by
  intro W C no k e R r t hk
  obtain ⟨u,hu,z,hz,hz'⟩ := hk _ _ _ hi
  exact ⟨w+u,by push_cast;linarith,z,hp e (fun i => k (f i)) hz,hz'⟩

theorem Pays.pre {a : Code B A} (hp : Pays g p x P h)
    (ha : Meets (a.run (height g) y) x 0 0) : Pays g (Flow.after a p) y P h := by
  apply ((hp.after ha).weaken (max_le (Nat.zero_le _) le_rfl)).change
  rintro i z _ ⟨w,he,rfl⟩
  simpa using he

theorem Pays.chain {a : Code B A} (hp : Pays g p x P h)
    (ha : Meets (a.run (height g) y) x w b)
    (hf : ∀ i z c, P i z c → P' i z (w+c)) : Pays g (Flow.after a p) y P' (max b h) := by
  apply (hp.after ha).change
  rintro i z _ ⟨w,he,rfl⟩
  exact hf _ _ _ he

theorem Pays.raw {i : I} {a : Code A B} {P : I → B K → ℝ → Prop}
    (he : Meets (a.run (height g) x) y w h) (hp : P i y w) :
    Pays g (Flow.send (V:=fun _ : I => B) i a) x P h :=
  Pays.send (V:=fun _ : I => B) (i:=i) he hp

theorem Pays.ret {i : I} {a : Code A B} {P : I → B K → ℝ → Prop}
    (he : Meets (a.run (height g) x) y 0 0) (hp : P i y 0) :
    Pays g (Flow.send (V:=fun _ : I => B) i a) x P h :=
  Pays.raw (he.weaken le_rfl (Nat.zero_le _)) (by simpa using hp)
end Rank2.Local
