import Rank2.OnlineExposure.Basin
import Rank2.OnlineExposure.Leg

set_option autoImplicit false
set_option maxRecDepth 4096
set_option maxHeartbeats 800000
namespace Rank2.OnlineExposure
open Online Internal Internal.Cut Expose Expose.Play Expose.Device Audit
open Internal.Bridge (frames)
open Audit.Play (Recorded Directed)
open Rank2.Prime (Edge)
open Rank2.Forest
open Audit.Play (BasinInfo CrownInfo phaseTwo)
variable {m d k L c a b : ℕ} {A B : Wire}
variable {K I J : Type} {N n l i w j u : ℕ} {D : Wire}
variable {G : Roads m} {P Q : Claim m} {R : Request m} {hd : 6 ≤ d}
  {X Y : Set (Fin m)} {x y r t o : Fin m} {p : Grow.Parent m} {α β : MaskBits m}
  {f : Gear d m (frames m)}
variable {u' v l' z : Fin m} {B₀ : Basin x y r}


namespace Program

variable {a₀ : Gear d m k} {yes no : Unit → Script d m k}
  {E F : Grow.Relation m} {V W : Tape m}

theorem Wins.testArc (he : LeadsTo P (edge x r))
    (hy : Wins a₀ G i b (add P (bad x r u' t)) (yes ()))
    (hn : Wins a₀ G i b (add P (fits x r u' t)) (no ())) :
    Wins a₀ G i (1+b) P (Program.branch d k (.arc x r u' t) yes no) := by
  apply Wins.branch (fun _ _ W => Edge W x r ∧ ¬FitsCells W x r u' t) (fun _ => Iff.rfl)
  · exact Wins.infer (fun e => ⟨e.1,e.2.2⟩) hy
  exact Wins.infer (fun e => ⟨e.1,not_not.mp (fun f => e.2 ⟨he e.1,f⟩)⟩) hn

def reject (k : ℕ) (hd : 6 ≤ d) (x r t : Fin m) : Script d m k :=
  check k (Trio x r t) hd (fun _ => finish k hd x r t)

theorem Wins.noRow (he : LeadsTo P (edge x r)) (hn : LeadsTo P (bad x r x t)) :
    Wins a₀ G i (1+b) P (Program.reject k hd x r t) := by
  apply Wins.check
  exact Wins.impossible (fun e => hn e.1
    (Good.row_self e.2 (x := 0) (r := 1) (he e.1) 2))

theorem Wins.noCol (he : LeadsTo P (edge x r)) (hn : LeadsTo P (bad x r t r)) :
    Wins a₀ G i (1+b) P (Program.reject k hd x r t) := by
  apply Wins.check
  exact Wins.impossible (fun e => hn e.1
    (Good.col_self e.2 (x := 0) (r := 1) (he e.1) 2))

abbrev AtCorner (d m k : ℕ) := Fin m → Fin m → Fin m → Fin m → Script d m k
abbrev Race (d m k : ℕ) := Fin m → Fin m → ℕ → ℕ → ℕ → ℕ → Script d m k

/-- Original tapes and two offsets, so that advancing one trail does
not grow a chain of closures. -/
def descent (k : ℕ) (hd : 6 ≤ d) (x r : Fin m) (V W : Tape m) (go : AtCorner d m k) :
    ℕ → Race d m k :=
  descend (P:=fun _ => Race d m k)
    (fun _ _ t _ _ _ _ => reject k hd x r t)
    (fun _ more u t j n l s =>
      if n = 0 then reject k hd x r t else
      if s = 0 then reject k hd x r u else
      let a := V (j+1)
      let b := W (l+1)
      branch d k (.arc x r a t)
        (fun _ => more () a t (j+1) (n-1) l s)
        (fun _ => branch d k (.arc x r u b)
          (fun _ => more () u b j n (l+1) (s-1))
          (fun _ => branch d k (.arc x r a b)
            (fun _ => more () a b (j+1) (n-1) (l+1) (s-1))
            (fun _ => go u t a b))))

theorem Wins.descent {go : AtCorner d m k} {s : ℕ}
    (he : LeadsTo P (edge x r))
    (he₁ : ∀ {a b}, E a b → LeadsTo P (edge b a))
    (he₂ : ∀ {a b}, F a b → LeadsTo P (edge a b))
    (hk : ∀ v ∈ X, ∀ t ∉ X, ∀ a b', Wins a₀ G i b (add P (corner x r v t a b')) (go v t a b'))
    (pu : Leg E X u' x V j n) (pt : Leg F Xᶜ t r W l s)
    (c : ℕ) (hc : n+s ≤ c) :
    Wins a₀ G i (3*c+1+b) (add P (bad x r u' t))
      (Program.descent k hd x r V W go c u' t j n l s) := by
  induction c generalizing u' t j l n s with
  | zero =>
    have e : n = 0 := by omega
    subst n
    obtain rfl := pu.done
    exact Wins.noRow (fun e => he e.1) (fun e => e.2)
  | succ c ih =>
    cases n with
    | zero =>
      obtain rfl := pu.done
      exact Wins.pay (n:=1+b) (by omega)
        (Wins.noRow (fun e => he e.1) (fun e => e.2))
    | succ n =>
      cases s with
      | zero =>
        obtain rfl := pt.done
        exact Wins.pay (n:=1+b) (by omega)
          (Wins.noCol (fun e => he e.1) (fun e => e.2))
      | succ s =>
        rw [show 3*(c+1)+1+b = 1+(1+(1+(3*c+1+b))) by omega]
        simp only [Program.descent, Online.descend, Nat.succ_ne_zero, ↓reduceIte]
        refine Wins.testArc ?_ ?_ ?_
        · exact fun e => he e.1
        · exact Wins.reduce (by omega)
            (fun e => ⟨e.1.1,e.2⟩) (ih pu.tail pt (by omega))
        refine Wins.testArc ?_ ?_ ?_
        · exact fun e => he e.1.1
        · exact Wins.reduce (by omega)
            (fun e => ⟨e.1.1.1,e.2⟩) (ih pu pt.tail (by omega))
        refine Wins.testArc ?_ ?_ ?_
        · exact fun e => he e.1.1.1
        · exact Wins.infer (fun e => ⟨e.1.1.1.1,e.2⟩) (ih pu.tail pt.tail (by omega))
        refine Wins.reduce (n:=b) (by omega) ?_ (hk u' pu.here t pt.here _ _)
        intro K _ W hh
        have h₀ := hh.1.1.1.1
        exact ⟨h₀,he₁ pu.edge h₀,he₂ pt.edge h₀,hh.1.1.1.2,hh.1.1.2,hh.1.2,hh.2⟩


end Program

end Rank2.OnlineExposure
