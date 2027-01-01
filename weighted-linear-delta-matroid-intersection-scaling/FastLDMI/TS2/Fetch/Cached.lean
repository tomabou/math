import FastLDMI.TS2.Fetch.Map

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
variable {P : Script (Fin n) K} {i : Fin n} {v : Fin n × Fin n}
    {l : List (Dag.Label (Fin n) K)} {d : List (Key n)}

open TF
variable {V : Type} {U : List (Entry V K)} {E : Engine V K} {q : List V}
    {D F : List (List V)} {m b : ℕ}

variable [Fintype V] [DecidableEq V] {h : V → V} {B : Matrix V V K}
    {A : Site V K} {Y : List (Band (Fin n) V K)}
    {r : Fin n → V → K} {z : Fin n → Finset V}
    {G : Book V K l.length} {o : Order (Fin n)} {o' : AxesOrder}

theorem listed (p : Pack h B c r z 0 U Y) (f : TF.Complete h B A r z Y C T l G)
    (v : List.Forall₂ (Correct (symbols C)) l d) (g : Gather U d D b) :
    TF.Good (table U l D) G (c+150000000) ∧ Fast (table U l D) ∧ Unique (table U l D) := by
  have e : D.length = l.length := g.length.trans v.length_eq.symm
  have readAt (i : Fin l.length) (q : List V) (t : ℕ) (a : lookup D i.val q t) :
      q.Nodup ∧ q.toFinset = G.pick i ∧ t = 5 := by
    obtain ⟨_,j⟩ := lookup_valid v g i q t a
    obtain ⟨u,w,_⟩ := p.fetch_spec f j
    exact ⟨u,w,a.choose_spec.2⟩
  refine ⟨⟨rfl,(p.joined f (standardOrder _)).run,p.joined_time f,?_,?_⟩,?_,?_⟩
  · intro i
    exact ⟨_,_,show i.val < D.length by rw [e];exact i.isLt,rfl,rfl⟩
  · intro i q t a
    obtain ⟨u,w,j⟩ := readAt i q t a
    exact ⟨u,w,by nlinarith [Nat.zero_le c,show 0 < (l.length+1)^2 by positivity]⟩
  · intro i q t a
    have w : i < l.length := by rw [←e];exact a.choose
    obtain ⟨u,h,j⟩ := readAt ⟨i,w⟩ q t a
    refine ⟨by omega,?_⟩
    change q.length ≤ l.length+1
    rw [← List.toFinset_card_of_nodup u,h,f.rule.dim]
    exact card_le_card (f.rule.pick _).sub
  · rintro _ _ _ _ _ ⟨_,rfl,rfl⟩ ⟨_,rfl,rfl⟩
    exact ⟨rfl,rfl⟩

end Fetch

end
end FastLDMI.TS2
