import NR15.Sparse.Meter

set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Shuttle

open NR53 Matrix Finset Module NR53.Wedge NR53.Skew Spin Spin.Deferred
open NR53.Branched Spin.Deferred.Ledger Wedge.Recover
open Spin.Deferred.Circuit
open scoped Classical
variable {F : Type} [Field F] [DecidableEq F] {I : Type*} {X Y : Type}
  {m n r k j o i h : ℕ} {T U : I → ℝ} {a : I → X}
  {V : Type} [Fintype V] [DecidableEq V] {g : V} {B : Base V n} {D : V → Act F n}
  {e : Fin m ↪ Fin n} {H : Form F (Fin m → F)} {σ : Fin m → Bool}
  {l : List V} {d : Desk F} {b : Flip.Board F} {x : Flank F}

variable {N R J : I → ℕ}

theorem paid_post (a : I → Refinement F) (v : ∀ i, Fit (a i).1 (N i) (R i) (J i)) :
    Paid F a (fun i => (a i).post) (fun i => rate (N i) (R i) (J i)) := by
  refine (paid_second a v).congr ?_
  intro i
  obtain ⟨V,inst,B,D,k,σ,H,q,_,_⟩ := (v i).panel
  obtain ⟨l,t⟩ := listing V
  exact second_post q t (v i).width

open Pull

theorem paid_before' (a : I → Pull.PileRows F)
    (w : ∀ i, Panel (a i).1 (N i) (R i) (J i)) (b : ∀ i, (a i).2.1 ≤ R i) :
    Paid F a (fun i => Pull.before (a i).1 (a i).2.1 (a i).2.2)
      (fun i => ((N i+1:ℕ):ℝ)*R i*((J i:ℝ)+1)) := by
  let T := fun i => rate (N i) (R i) (J i)
  have c : Budget T := fun i => one ..
  have u : ∀ i, ArrayCost (a i).2.1 (span (a i).1.width) (T i) := by
    intro i
    rw [(w i).width]
    exact available (b i) _ _
  have v := Paid.input (F:=F) (a:=a) (T:=T)
  have y := (v.fst.pair (v.snd.fst.pair (paid_gather _ c u))).seq (paid_slide true _ c u)
  have f := (Pull.fixed_blank Fixed.left).paid a c (F:=F)
  let G := fun i => lineUp (a i).1 (a i).2.1 (a i).2.2
  have z : Paid F a G T :=
    ((v.fst.pair f).pair (v.snd.fst.pair ((Fixed.num 0).empty.paid a c))).pair y
  have g : ∀ i, Fit (G i).1 (N i) (R i) (J i) :=
    fun i => ⟨w i,congrArg span (w i).width,b i⟩
  have s := (v.fst.pair (v.snd.fst.pair (z.seq (Shuttle.paid_post _ g)))).seq
    (paid_slide false _ c u)
  exact s.grow 6 (fun i => by simpa using scale (N i) (J i) (w i).positive)


end NR15.Shuttle
