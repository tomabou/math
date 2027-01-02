import NR15.Regrade.Route
import NR15.Press.Counts
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Regrade

open NR53 NR53.Front NR53.Phys NR53.Phys.Reader NR53.Repair NR53.Repair.Actual
open NR53.Repair.Actual.Forest NR53.Repair.Actual.Middle NR53.Branched
open NR53.Branched.Rescan.Renew
open NR53.Wedge NR53.Wedge.Spin NR53.Phase NR53.Substitute.Pool
open NR15.Slope NR15.Meter NR15.Descent Finset
open scoped Classical symmDiff
variable {F : Type} [Field F] [DecidableEq F] {n r p h d o k j₀ t b H N R W : ℕ}
  {A : Mat F r p} {c w : Fin p → ℤ} {J : Selection p} {S : Selection r} {L : Prices r h}
  {τ ν : Reprice.Task (Ordinary.Name p S) n} {a : Layout p S n}
  {v : Addr} {l : Ordinary.Answer} {z : Cabinet F} {x : Tableau F}
  {old newer m : Mem Bool} {labels : Mem ℕ} {y : Panel F} {u : Bank.Old F n}
  {K C D G : Matrix (Fin n) (Fin n) F} {M B : (Fin n → F) →ₗ[F] (Fin n → F)}
  {i j : Fin n} {P : Mouth.Scale} {s : Raise.Batch F} {X : Meter.Source F n}
variable [NeZero n]
variable {out : Raise.Done F} {z' : Cabinet F} {u' : Bank.Old F n}
  {α : Spin.Structure (Fin n)} {q : Fin n → ℤ}
  {A₀ : Ext F (Fin n → F) ≃ₗ[F] Ext F (Fin n → F)}
  {ν₀ : Reprice.Task (Ordinary.Name p S) n}
  {V : Grid F}
open NR53.Phys.Uncut NR53.Phys.Uncut.Timeline.Track
variable {solver : Sparse.Input F → Sparse.Stage F}
open NR15.Shoal
variable {T cap e f : ℕ} {b₁ b₀ : Bank.New F n}
  {book : Mem Chain.Strip} {Z₀ Z₁ : Chain.Desk F} {δ μ : ℝ}
set_option quotPrecheck false
variable (v₀ : Trip τ A c L l v d old newer labels z x K M P R W H m solver y u book k t B ν G D)
local notation "X₀" => source τ z x old newer P R
local notation "s₀" => batch n d p H v old newer (Shoal.floor d y) x
local notation "out₀" => ((s₀).changes solver)
local notation "g₀" => destination ν s₀ out₀
local notation "init₀" => Descent.initial X₀ K

theorem trip (v₁ : Frame τ A c L l v d old newer labels z x K M)
    (w : Meter.tall P R (Ridge.deck n z)) (y₀ : Bound P n d W H)
    (r₀ : Handoff.Marked (hits (Branched.layout τ) old newer) m)
    (issuer : Issuer F) (g : HotSolves solver) :
    ∃ y u book k t B ν G D, Trip τ A c L l v d old newer labels z x K M
      P R W H m solver y u book k t B ν G D := by
  obtain ⟨_,_,a⟩ := v₁.ready
  obtain ⟨y,book,u,k,t,r,j,e⟩ := (enter a w).run r₀
  obtain ⟨B,ν,G,D,h⟩ := material a r y₀.small y₀.label j.ends.2
    (Shoal.route j v₁.plain) issuer g
  exact ⟨y,u,book,k,t,B,ν,G,D,v₁,y₀,r,j,e,h⟩

theorem count (a : Layout p S n) (old newer : Mem Bool) :
    #(hits a old newer).toFinset = 2*#(chosen p old ∆ chosen p newer) := by
  let V := chosen p old ∆ chosen p newer
  have c : (a.order V).Nodup := (a.fresh V S).of_append_left
  have g : (hits a old newer).toFinset = (a.order V).toFinset := by
    ext j
    simp only [Set.mem_toFinset,List.mem_toFinset];rfl
  rw [g,List.toFinset_card_of_nodup c,Press.real_size]

include v₀ in
theorem Trip.span : t ≤ 2*(chosen p old ∆ chosen p newer).card * R := by
  have h : t ≤ #(hits (Branched.layout τ) old newer).toFinset * R := v₀.map.limit
  rwa [count] at h

def base (solver : Sparse.Input F → Sparse.Stage F) (n : ℕ)
    (z : Cabinet F) (x : Tableau F) (s : Raise.Batch F) (labels : Mem ℕ) :=
  (hot_workplace solver n z x s labels 0 (fun _ _ => 0)).1

def bottom (solver : Sparse.Input F → Sparse.Stage F) (u : Bank.Old F n)
    (D : Matrix (Fin n) (Fin n) F) (z : Cabinet F) (x : Tableau F)
    (s : Raise.Batch F) (labels : Mem ℕ) : Bank.New F n :=
  ground u D (base solver n z x s labels)



local notation "low₀" => bottom solver u D (Shoal.floor d y) x s₀ labels

def restored (s : Raise.Batch F) (solver : Sparse.Input F → Sparse.Stage F) (b₁ : Bank.New F n) :=
  settleTable n b₁.state (s.changes solver).1

structure Result (τ : Reprice.Task (Ordinary.Name p S) n)
    (A : Mat F r p) (c : Fin p → ℤ) (L : Prices r h) (l : Ordinary.Answer)
    (v : Addr) (d : ℕ) (old newer : Mem Bool) (labels : Mem ℕ)
    (z : Cabinet F) (x : Tableau F) (K : Matrix (Fin n) (Fin n) F)
    (P : Mouth.Scale) (R t : ℕ)
    (s : Raise.Batch F) (solver : Sparse.Input F → Sparse.Stage F)
    (ν : Reprice.Task (Ordinary.Name p S) n) (G : Matrix (Fin n) (Fin n) F)
    (b₁ : Bank.New F n) : Prop where
  good : Bank.Good (destination ν s (s.changes solver)) (Descent.initial (source τ z x old newer P R) K) b₁
  fit : Peak.Fit (source τ z x old newer P R) (destination ν s (s.changes solver)) G
      (Descent.initial (source τ z x old newer P R) K) b₁
  tall : Meter.tall P R (Ridge.deck n b₁.state)
  receipt : Receipt τ A (markedCost c (chosen p newer)) L (chosen p newer) l v d (2*t)
    b₁.state (restored s solver b₁)
  cover : Deposit.Surcharge (source τ z x old newer P R) b₁ (extra p old newer)

variable {zs : List (Ridge.Stroke F n)} {fee : ℕ} {miss : List (Fin n) → ℕ}

include v₀ in
set_option maxHeartbeats 1320000 in
theorem finish (a : Ascent.Rise X₀ g₀ book 0 init₀ u k t low₀ b₁ zs e fee miss) :
    Result τ A c L l v d old newer labels z x K P R t s₀ solver ν G b₁ := by
  obtain ⟨_,_,j⟩ := v₀.job.ready
  have y₀ := v₀.floor
  have h : Peak.Fit X₀ g₀ G u low₀ := y₀.fit 0 (fun _ _ => 0)
  have y' : Measured n 0 (low₀).state := (y₀.output 0 (fun _ _ => 0)).2.2.2.2
  have m : Measured n (2*t) b₁.state := Sail.mono (Sail.fold a y') (by omega)
  have f := Shoal.lift a y₀.terms h
  have r := y₀.receipt j v₀.job.exterior j.observe a.top m
  exact ⟨a.top,f,Sail.cap a y₀.terms.color.symm h v₀.size.pair v₀.map.ends.2 v₀.map.starts,
    r,limited j v₀.job.traced v₀.job.exterior a.top f y₀.update.move y₀.target.place r⟩


end NR15.Regrade
