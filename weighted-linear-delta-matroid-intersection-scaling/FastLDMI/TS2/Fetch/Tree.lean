import FastLDMI.TS2.Fetch.Plant

open Matrix Finset LDMI Sum
open scoped Matrix symmDiff
namespace FastLDMI.TS2
open Polar Arms
noncomputable section
namespace Fetch

open Dag
variable {n : ℕ} {K : Type} [Field K] [DecidableEq K] {k c : ℕ}
    {M : Fin n → Symbol (Fin n) K} {s t a w : Finset (Fin n)}
    {x : Symbol (Fin n) K} {u : List (Mark (Fin n) K)}
    {T : List (Fin n × Fin n)} {S : List (Script (Fin n) K)}
    {C : Dag.Board (Fin n) K}

open TF
variable {V : Type} [Fintype V] [DecidableEq V] {h : V → V} {B : Matrix V V K}
    {A : Site V K} {E : Engine V K} {U : List (Entry V K)}
    {s : Finset V} {b m : ℕ}

variable {D : Splitter V K} {ol : AxesOrder}

theorem tiny_promise (p : Clean h B A.zone) (a : A.Active h B)
    (m : A.zone.card ≤ 2) : Promise h B D ol b k A := by
  obtain ⟨E,t,w⟩ := tiny_exists a p m
  refine ⟨⟨_,_,.single m w⟩,fun E t q => ?_⟩
  cases q with
  | branch y => exact (y.not_ge m).elim
  | single _ x =>
    obtain ⟨l,u,F,r,z⟩ := x.output a p
    refine ⟨?_,⟨1,F,r,z.mono (by unfold TF.rate;omega)⟩,?_,x.unique⟩
    case refine_2 =>
      cases x
      simp [Fast,leaf,steps]
    rw [l,show inspect = 7 from rfl]
    unfold prep
    ring_nf;omega

theorem node_budget {x y z : ℕ} (n' : 2 < n) (q : x ≤ b*n^2)
    (r : y ≤ prep b k*n^2 + 11*n + 3) (p : z ≤ (4*rate k+60000000)*n^2) :
    inspect+x+y+z ≤ prep b (k+1)*n^2 := by
  have a : 11*n + 10 ≤ 20*n^2 := by nlinarith
  unfold prep at r ⊢
  unfold TF.rate at p
  unfold inspect
  simp only [steps,List.length_cons,List.length_nil]
  ring_nf at *
  omega

theorem large_promise (axis : Axis V) (p : Clean h B A.zone) (a : A.Active h B)
    (m : 2 < A.zone.card) (v : Splits h B D b)
    (ih : ∀ Q, Slice h B A.zone Q → ∀ X ∈ Q, Promise h B D ol b k X) :
    Promise h B D ol b (k+1) A := by
  constructor
  · obtain ⟨Q,t,z⟩ := v.exists_run _ p a m
    have e := (v.correct _ p a m _ _ z).1
    obtain ⟨U,n,r⟩ := germ_exists (ih _ e)
    obtain ⟨E,l,f⟩ := capture_exists axis ol (r.loaded e.march (ih _ e)).1 e a m
    exact ⟨_,_,.branch m z r f⟩
  intro E y w
  cases w with
  | single h => exact (m.not_ge h).elim
  | branch _ x g u =>
    obtain ⟨r,e⟩ := v.correct _ p a m _ _ x
    obtain ⟨i,d,s⟩ := g.loaded r.march (ih _ r)
    obtain ⟨z,⟨n,F,q,b⟩,j⟩ := u.sound axis i r a m s
    exact ⟨node_budget m e d z,⟨n,F,q,b.mono (by unfold TF.rate;omega)⟩,j⟩

theorem prepared (axis : Axis V) (p : Clean h B A.zone) (a : A.Active h B)
    (m : A.zone.card ≤ 2^k) (v : Splits h B D b) : Promise h B D ol b k A := by
  induction k generalizing A with
  | zero =>
    rw [pow_zero] at m
    exact tiny_promise p a (by omega)
  | succ k ih =>
    by_cases y : A.zone.card ≤ 2
    · exact tiny_promise p a y
    have t := lt_of_not_ge y
    refine large_promise axis p a t v (fun Q e X h => ?_)
    have q := e.small t h
    rw [pow_succ] at m
    exact ih (e.march.clean_site p h) (e.march.member h).1 (by omega)

end Fetch

end
end FastLDMI.TS2
