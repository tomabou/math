import Rank2.OnlineExposure.Roads
import Rank2.Internal.AuditGraft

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

abbrev Extended (m : ℕ) := Grow.Parent m × MaskBits m

theorem Wins.graft {T : Span X} {u : Fin m} (s : Recorded T x)
    (hX : carrier α = X) (hu : u ∈ X) (ht : t ∉ X)
    {q : Extended m → Script d m (frames m)}
    (hk : ∀ (T' : Span (insert t X)) (z : Recorded T' x),
      (∀ ⦃i j⦄, (i,j) ∈ T'.arcs → Join T u t i j) →
      ∀ β : MaskBits m, carrier β = insert t X → Wins f G i b P (q (z.parent,β))) :
    Wins f G i (m+b) P (Search.graft s.parent α u t q) := by
  refine Program.pay (S := fun z => z.1 = Function.update s.parent t u ∧
    carrier z.2 = insert t X) ?_ ?_
  · intro K _ _ g a W _
    exact Search.graft_ok s.parent hX u t
  rintro ⟨p,z⟩ ⟨hp,hz⟩
  dsimp only at hp hz
  have hp' : Grow.Forest (Join s.valid.span u t) {x} (insert t X) p :=
    hp.symm ▸ s.valid.graft hu ht
  refine hk hp'.span (Audit.Play.record hp') ?_ z hz
  intro j k hj
  change Graph (Grow.links p) j k at hj
  rw [hp] at hj
  have h := s.valid.graft_edges hu ht hj
  change (j,k) ∈ Grow.links s.parent ∨ _ at h
  rw [←s.known] at h
  exact h

def initialPair (x y : Fin m) : Ticket d m k (Extended m) :=
  Search.graft id (point x) x y

theorem Wins.initialPair (hne : x ≠ y)
    {q : Extended m → Script d m (frames m)}
    (hk : ∀ (R : Span ({x,y} : Set (Fin m))) (s : Recorded R x),
      (∀ ⦃i j⦄, (i,j) ∈ R.arcs → i = x ∧ j = y ∨ i = y ∧ j = x) →
      ∀ β : MaskBits m, carrier β = {x,y} → Wins f G i b P (q (s.parent,β))) :
    Wins f G i (m+b) P (Program.initialPair x y q) := by
  let a := Grow.Forest.start (fun _ _ => True) ({x} : Set (Fin m))
  have h : y ∉ ({x} : Set (Fin m)) := hne.symm
  apply Wins.graft (Audit.Play.record a) point_set (u := x) rfl h
  rw [Set.pair_comm] at hk
  intro R s hs
  apply hk R s
  intro i j he
  rcases hs he with h|h
  · change Graph (Grow.links id) i j at h
    simp [Grow.links_iff,Grow.arc_iff] at h
  exact h

def branch (d k : ℕ) (p : Tag m) (yes no : Unit → Script d m k) : Script d m k :=
  ask d k p (fun v => if v then yes () else no ())

section
variable {a : Gear d m k} {yes no : Unit → Script d m k}

theorem Wins.branch {p : Tag m} (Q : Claim m)
    (he : ∀ {K : Type} [Field K] (W : Cells m K), Tag.trueAt W p ↔ Q K W)
    (hy : Wins a G i b (add P Q) (yes ())) (hn : Wins a G i b (add P (neg Q)) (no ())) :
    Wins a G i (1+b) P (Program.branch d k p yes no) := by
  apply Wins.ask
  intro v
  cases v
  · exact Wins.infer (fun hh => ⟨hh.1,fun e => Bool.false_ne_true
      (hh.2.mpr ((he _).mpr e))⟩) hn
  · exact Wins.infer (fun hh => ⟨hh.1,(he _).mp (hh.2.mp rfl)⟩) hy

theorem Wins.testEdge (hy : Wins a G i b (add P (edge x y)) (yes ()))
    (hn : Wins a G i b (add P (neg (edge x y))) (no ())) :
    Wins a G i (1+b) P (Program.branch d k (.edge x y) yes no) :=
  Wins.branch (edge x y) (fun _ => Iff.rfl) hy hn

theorem Wins.testLarge (hy : Wins a G i b (add P (large x y)) (yes ()))
    (hn : Wins a G i b (add P (neg (large x y))) (no ())) :
    Wins a G i (1+b) P (Program.branch d k (.large x y) yes no) :=
  Wins.branch (large x y) (fun _ => Iff.rfl) hy hn

def each (k : ℕ) (hd : 6 ≤ d) (σ : Fin n → Fin 6 → Fin m)
    (go : Unit → Script d m k) : Script d m k :=
  series k σ hd go _ le_rfl

theorem Wins.each {σ : Fin n → Fin 6 → Fin m}
    (hk : Wins a G i b (add P (fun K _ W => ∀ i, site (σ i) K W)) (yes ())) :
    Wins a G i (n+b) P (Program.each k hd σ yes) := by
  refine Cert.pay (Cert.series (J:=need G P) hk ?_) ?_
  · intro K _ M e h
    exact ⟨e.1,e.2,fun i => (good_window G (σ i) P ⟨e,h i i.isLt⟩).2.2⟩
  rw [bill_add]
  exact Nat.add_le_add_right (Nat.mul_le_mul_left _ (test_le k)) _

end


end Program

end Rank2.OnlineExposure
