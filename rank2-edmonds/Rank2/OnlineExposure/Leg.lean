import Rank2.OnlineExposure.Network
import Rank2.Internal.AuditBasin

set_option autoImplicit false
set_option maxRecDepth 4096
set_option maxHeartbeats 800000
namespace Rank2.OnlineExposure
open Online Internal Internal.Cut Expose Expose.Play Expose.Device Audit
open Internal.Bridge (frames)
open Audit.Play (Recorded Directed)
open Rank2.Prime (Edge)
open Rank2.Forest

variable {m d k L c a b : ℕ} {A B : Wire}
variable {K I J : Type} {N n l i w j u : ℕ} {D : Wire}
variable {G : Roads m} {P Q : Claim m} {R : Request m} {hd : 6 ≤ d}
  {X Y : Set (Fin m)} {x y r t o : Fin m} {p : Grow.Parent m} {α β : MaskBits m}
  {f : Gear d m (frames m)}


namespace Program

abbrev Tape (m : ℕ) := ℕ → Fin m

def tape (w : Grow.Route m) : Tape m :=
  fun i => if h : i < m+1 then w ⟨i,h⟩ else w 0

def detour (v : Tape m) (n : ℕ) (y r : Fin m) : Tape m :=
  fun i => if i ≤ n then v i else if i = n+1 then y else r

structure Leg (E : Grow.Relation m) (X : Set (Fin m)) (u x : Fin m)
    (v : Tape m) (j n : ℕ) : Prop where
  first : v j = u
  last : v (j+n) = x
  inside : ∀ i, j ≤ i → i ≤ j+n → v i ∈ X
  step : ∀ i, j ≤ i → i < j+n → E (v i) (v (i+1))

variable {E F : Grow.Relation m} {v : Tape m} {w : Grow.Route m} {t u' : Fin m}

theorem Leg.read {p : Grow.Parent m} (h : Grow.Path p X t x n w) (hn : n ≤ m)
    (hs : ∀ i j, Grow.back p i j → E i j) :
    Leg E X t x (tape w) 0 n := by
  constructor
  · simpa [tape] using h.first
  · simp only [tape,zero_add,dite_eq_left (show n < m+1 by omega)]
    exact h.last _ rfl
  · intro i _ hi
    rw [tape,dite_eq_left (show i < m+1 by omega)]
    exact h.inside _ (by dsimp;omega)
  intro i _ hi
  rw [tape,dite_eq_left (show i < m+1 by omega),tape,dite_eq_left (show i+1 < m+1 by omega)]
  exact hs _ _ (h.edge ⟨i,by omega⟩ (by dsimp;omega))

theorem Leg.here (h : Leg E X t x v j n) : t ∈ X :=
  h.first ▸ h.inside _ le_rfl (by omega)
theorem Leg.there (h : Leg E X t x v j n) : x ∈ X :=
  h.last ▸ h.inside _ (by omega) le_rfl
theorem Leg.done (h : Leg E X t x v j 0) : t = x :=
  h.first.symm.trans h.last
theorem Leg.edge (h : Leg E X t x v j (n+1)) : E t (v (j+1)) := by
  rw [←h.first]
  exact h.step _ le_rfl (by omega)
theorem Leg.tail (h : Leg E X t x v j (n+1)) :
    Leg E X (v (j+1)) x v (j+1) n := by
  refine ⟨rfl,by rw [show j+1+n = j+(n+1) by omega,h.last],?_,?_⟩
  · exact fun i a b => h.inside i (by omega) (by omega)
  exact fun i a b => h.step i (by omega) (by omega)

theorem Leg.detour (h : Leg E X t x v 0 n) (hy : y ∈ X) (hr : r ∈ X)
    (he : ∀ a b, E a b → F a b) (h₁ : F x y) (h₂ : F y r) :
    Leg F X t r (Program.detour v n y r) 0 (n+2) := by
  constructor
  · simp [Program.detour,h.first]
  · simp [Program.detour]
  · intro i _ hi
    rw [Program.detour]
    split
    · exact h.inside i (by omega) (by omega)
    split <;> assumption
  intro i _ hi
  have hl : v n = x := by simpa using h.last
  by_cases hlt : i < n
  · simp only [Program.detour,ite_eq_left hlt.le,ite_eq_left (show i+1 ≤ n from hlt)]
    exact he _ _ (h.step i (by omega) (by omega))
  by_cases hi' : i=n
  · subst i;simpa [Program.detour,hl] using h₁
  rw [show i=n+1 by omega]
  simpa [Program.detour] using h₂

def outside (α : MaskBits m) : MaskBits m := fun i => !(α i)

@[simp] theorem outside_set : carrier (outside α) = (carrier α)ᶜ := by
  ext i;simp [carrier,outside]

theorem Wins.inside {T : Span X} (s : Recorded T x) (hX : carrier α = X) (ht : t ∈ X)
    {go : Search.Result m → Script d m (frames m)}
    (hk : ∀ a, Leg (Graph T.arcs) X t x (tape a.2.2) 0 a.1.val → Wins f G i b P (go a)) :
    Wins f G i (m+b) P (Search.path s.parent α t x go) := by
  refine Program.pay (S:=fun a => Grow.Path s.parent X t a.2.1 a.1.val a.2.2 ∧
    (a.2.1 = x ∨ s.parent a.2.1 ∉ X ∧ Grow.back s.parent a.2.1 (s.parent a.2.1))) ?_ ?_
  · intro K _ _ g u W _
    exact Search.path_ok s.valid hX ht ht
  intro a ha
  have e : a.2.1 = x := ha.2.resolve_right fun h => h.1 (s.valid.arrow h.2).1
  apply hk
  exact Leg.read (e ▸ ha.1) (by omega) (fun _ _ h => T.symm (s.valid.arrow h).2.2)

theorem Wins.outside (s : Grow.Forest (Graph G.arcs) {r} Set.univ p)
    (hX : carrier α = X) (ht : t ∉ X)
    {go : Search.Result m → Script d m (frames m)}
    (hk : ∀ a, Leg (Graph G.arcs) Xᶜ t a.2.1 (tape a.2.2) 0 a.1.val →
      (a.2.1 = r ∨ p a.2.1 ∈ X ∧ Graph G.arcs a.2.1 (p a.2.1)) → Wins f G i b P (go a)) :
    Wins f G i (m+b) P (Search.path p (Program.outside α) t r go) := by
  refine Program.pay (S:=fun a => Grow.Path p Xᶜ t a.2.1 a.1.val a.2.2 ∧
    (a.2.1 = r ∨ p a.2.1 ∉ Xᶜ ∧ Grow.back p a.2.1 (p a.2.1))) ?_ ?_
  · intro K _ _ g u W _
    exact Search.path_ok s (by simp [hX]) (Set.mem_univ _) ht
  intro a ha
  exact hk a (Leg.read ha.1 (by omega) (fun _ _ h => G.symm (s.arrow h).2.2))
    (ha.2.imp_right (fun e => ⟨not_not.mp e.1,G.symm (s.arrow e.2).2.2⟩))


end Program

end Rank2.OnlineExposure
