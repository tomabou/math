import NR15.Root.HaulRun

set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Root.Board
open NR53 NR15.Run Finset NR15.Root.Flag
open NR15.Root.Index (Job)
open NR15.Root.Fieldwork
open NR53.Wedge
open NR15.Root.DNS NR15.Root.DNS.Spine NR15.Root.DNS.RangeCheck NR15.DP NR53.Skew Matrix Module Schur
variable {F I J : Type} [Field F] [Fintype I] [Fintype J] [DecidableEq I] [DecidableEq J]
  {Y : J → Type} [∀ i, Fintype (Y i)] [∀ i, DecidableEq (Y i)]
  {a b c o : ∀ i, Y i} {rank : ∀ i, Y i → ℕ} {i j : J} {k : I} {X : Finset J} {Z U W : Finset I}
  {M : Matrix (Plain I Y) (Plain I Y) F}
  {K B : Matrix (Axis I Y) (Axis I Y) F} {χ : Axis I Y → Bool}
  {S T Q D E G : Finset (Axis I Y)} {x y z : Axis I Y} {h p : Axis I Y → Axis I Y}
open Stroll Marks
variable [DecidableEq F] {ι : Axis I Y → ℕ} {s : Stack} {v : Cargo.Desk F}
    {l : List (Axis I Y)} {R V H P : Finset ℕ}
    {m n k₀ p₀ q₀ p₁ q₁ N : ℕ}
    {u u₁ u₂ u₃ : Place (Axis I Y) F}
    {permit : ℕ → Finset (Axis I Y) → Prop}
    {d₀ : Diary F} {c' : Cargo.Canvas F} {D' : Port.Factors F} {mask : Mem Bool}

open Haul Gate.Track
variable {kit : Kit} {level : Level} {cache cache' : Cache F} {rep : Gate.Horizon.Report F}
    {P₀ : Finset ℕ} {p₂ q₂ k₁ r X₀ : ℕ} {ε : ℝ}

structure Win (K : Matrix (Axis I Y) (Axis I Y) F) (rank : ∀ i, Y i → ℕ)
    (o a : ∀ i, Y i) (h : Axis I Y → Axis I Y) (W : Finset I)
    (ι : Axis I Y → ℕ) (χ : Axis I Y → Bool) (D : Finset (Axis I Y)) (N : ℕ)
    (permit : ℕ → Finset (Axis I Y) → Prop) (v : Cargo.Desk F) (kit : Kit)
    (u z u₁ : Place (Axis I Y) F) (p q p₀ q₀ : ℕ)
    (Q : Finset (Axis I Y)) (i : J) (x : Axis I Y) (P H : Finset ℕ)
    (rep : Gate.Horizon.Report F) (k m : ℕ) : Prop where
  head : March K h (priority I rank) ι χ (namesOf Y W) D N permit v u z p q
  tail : ∃ p' q', March K h (priority I rank) ι χ (namesOf Y W) D N permit v z u₁ p' q' ∧
    p₀ = p+p' ∧ q₀ = q+q'
  hit : Hit K rank o a h W z u₁ Q i x P H ι χ (Haul.ink v u₁.c) rep.2.1.2 k
  verdict : ∃ z' p' q', Haul.Reply kit z' u₁ v p' q' (Pipe.plus z.g P) (k+1) rep m
  paid : Haul.cost kit p₀ q₀ ≤ 1 + 2*Haul.cost kit p q

theorem Win.reply (w : Win K rank o a h W ι χ D N permit v kit u u₂ u₁ p₁ q₁ p₀ q₀ Q i x P H rep k₀ m) :
    Haul.Reply kit w.verdict.choose u₁ v w.verdict.choose_spec.choose
      w.verdict.choose_spec.choose_spec.choose (Pipe.plus u₂.g P) (k₀+1) rep m :=
  w.verdict.choose_spec.choose_spec.choose_spec

variable (g : Cargo.Open K h (priority I rank) ι χ D u.S N permit ε X₀ r v)
    (bounds : Haul.allowed ι D permit)
    (w : Scope K rank o a h W u.S)
    (e : ChainEnd K h (priority I rank) ι χ (namesOf Y W) D N permit v kit u u₁ p₀ q₀ (k₀+1))
    (q : Haul.Reply kit u₃ u₁ v p₂ q₂ P₀ (k₀+1) rep m)
include g bounds w e q

theorem Scope.won :
    ∃ z : Stroll.Place (Axis I Y) F, ∃ p q₁ Q i x P H, P₀ = Pipe.plus z.g P ∧
      Win K rank o a h W ι χ D N permit v kit u z u₁ p q₁ p₀ q₀ Q i x P H rep k₀ m := by
  rcases e with ⟨n,_⟩|⟨z,p,q',p',q'',t,k,y,f,h,rfl,rfl,r⟩
  · exact (Nat.succ_ne_zero _ n).elim
  obtain rfl := Nat.succ.inj y
  rcases classify q with ⟨n,_⟩|⟨k,upper,y,veto,best⟩
  · exact (Nat.succ_ne_zero _ n).elim
  obtain rfl := Nat.succ.inj y
  have d := Haul.print h.path.stop g.office bounds
  have at₀ := WindowAt.of_stride (WindowAt.refl d h.path.stop.rack.packed.layout.short)
    h.path.motion.stride
  have scope := Scope.march f.history w at₀ q.settled (fun _ b => veto _ (b.trans_le r))

  obtain ⟨z',p₁,q₁,p₂,q₂,Q,i,x,P,H,pr,su,r₁,r₂,rfl,atTest,win⟩ :=
    Scope.success h.path scope d q.settled r upper veto best
  refine ⟨z',_,_,Q,i,x,P,H,rfl,f.history.trans pr,⟨p₂,q₂,su,?_,?_⟩,win,⟨_,_,_,q⟩,?_⟩
  · omega
  · omega
  exact h.fee.trans (f.beyond pr (r.trans_lt atTest))

end NR15.Root.Board

