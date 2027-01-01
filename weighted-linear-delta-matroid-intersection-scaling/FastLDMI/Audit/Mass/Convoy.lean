import FastLDMI.Audit.Mass.Attach
import FastLDMI.Window.Convoy.Advance

/-! # Summing the actual sequence of individual updates -/

open Matrix Finset LDMI Sum
namespace FastLDMI.Audit.Mass
open Polar Arbor Gliding Distance Numeric Numeric.Dispatch
noncomputable section
set_option maxHeartbeats 410000
set_option synthInstance.maxSize 2600
set_option maxRecDepth 3200

variable {T I W K : Type} [Fintype T] [Fintype I] [DecidableEq T] [DecidableEq I]
  [DecidableEq W] [Field K]
  {B : Numeric.Tree T W} {S : Chart T I K} {D E : MatrixD (Axes T I) W}
  {P : Tier.Book (Axes T I) K} {Y : Tier.Bin (Axes T I) K}
  {L M : Polar.Change (Axes T I) K}
  {x y z : Store (Axes T I) K} {F J : Finset W} {t : Finset T}
  {A : Mat (Axes T I) K} {X : Matrix (Axes T I) (Axes T I) K}
  {u c θ l : ℤ} {d n N : ℕ} {i j : T} {a : Axes T I}
  {R : Axes T I → Prop} {σ τ : W → ℕ}
  {β : MM.Bank} {ε γ : ℝ}
  {α : I → ℤ} {y₀ : Numeric.Face T I K} {order : List W}
  {v : Axis (Axes T I)} {t₀ : Axis T} {w₀ : Axis W}
  {f : Tier.Install.Snapshot T I K} {z₀ : Zone} {data : LDMI.Check.Data T I}

open Shelf Ship
variable [DecidableEq K] {U : Type} [Fintype U] [DecidableEq U]
    {e : U → Axes T I} {g : Axes T I → U} {a₀ : Axis U} {w : W}
    {m r κ : ℕ} {s : Finset U} {p : Ship.Packet (Axes T I) K}

variable [Fintype W]
    {l₀ : List W} {q₀ : W → Option (Ship.Packet (Axes T I) K)}

theorem convoy (e : v.len+1 ≤ N) (a : Start B D S x X n) (k : F ⊆ B.verts)
    (p : B.Independent F)
    (q : Global.picked m B D S.live F)
    (legal : (twice B).Legal (double σ))
    (s : Convoy.AllJobs B D S F σ x X n v q₀ γ ε N m)
    (z : ∀ i ∈ F, ∃ p, q₀ i = some p ∧ Billed B D S i x X n (σ i) γ ε N p)
    (t : ∀ i ∈ F, (reach B D i).Nonempty)
    (d : l₀.Nodup) (j : 0 ≤ u) (b : ∀ i ∈ F, (σ i : ℤ) ≤ u) :
    mass (Convoy.seq v x F q₀ l₀).value.q ≤
      mass x.q + l₀.length * (Fintype.card (Axes T I) * (4*u)) := by
  induction l₀ with
  | nil => simp [Convoy.seq]
  | cons w l ih =>
    obtain ⟨n₀,d₀⟩ := List.nodup_cons.mp d
    have r := ih d₀
    rw [List.length_cons,Nat.cast_succ,add_mul,one_mul,←add_assoc,Convoy.seq]
    by_cases h : w ∈ F
    · obtain ⟨y,j',u₀⟩ := z w h
      rw [if_pos h,j']
      obtain ⟨M,g,_⟩ := Convoy.seq_ok a k p q legal s d₀
      have b₀ : w ∉ l.toFinset ∩ F :=
        fun c => n₀ (List.mem_toFinset.mp (mem_inter.mp c).1)
      have f₀ := (g.keep w h b₀).2
      have alt := g.ready.forest.toSurface.skew (Span.all _) a.alt
      exact (attach u₀ e (t w h) alt f₀.q (b w h)).trans (add_le_add_left r _)
    rw [if_neg h]
    exact r.trans (le_add_of_nonneg_right (by positivity))

theorem advance (h : Flight.Fleet β ε γ) (p : w₀.len ≤ 2*N) (m : v.len+1 ≤ N)
    (seed : T) (h₀ : N ≤ data.M^2)
    (all : ∀ e, e ∈ order) (a : Numeric.Valid A α B y₀)
    (q : Global.Plain data.M B D y₀ f.tree)
    (z : Numeric.Query data B y₀ F true none)
    (c : Global.picked data.M B D y₀.chart.live F)
    (width : B.Width y₀.chart F true (B.limit none order) σ)
    (run : Convoy.advance w₀ v seed β (Global.scene B D (Tier.Panel.display y₀ f) α F,σ)
      (x,E) d) (j : 0 ≤ u) (b : ∀ i ∈ F, (σ i : ℤ) ≤ u) :
    mass x.q ≤ mass f.tree.q + (2*N:ℤ) * (Fintype.card (Axes T I) * (4*u)) := by
  obtain ⟨X,t⟩ := Ship.first a q z
  obtain ⟨_,k,r⟩ := Ruler.independent z
  have l := width.legal all r
  obtain ⟨s,_⟩ := Convoy.book_ok h p m t all h₀ z width
  have v₀ := convoy m t k r c (twice_legal l) s
    (fun i u => jobs h m t all z width u)
    (fun _ h => Shelf.nonempty t z h rfl) w₀.nodup j b
  rw [← show _ = x from congrArg Prod.fst run.1]
  refine v₀.trans ?_
  exact add_le_add_right (mul_le_mul_of_nonneg_right (by exact_mod_cast p) (by positivity)) _


end
end FastLDMI.Audit.Mass
