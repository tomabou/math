import NR15.Tier.TfJournal

set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR53.Repair.Actual.Middle.Veil
open Matrix Finset Skew Skew.Hubs Front Phys Wedge Wedge.Spin
open Phys.Reader Phys.Reader.Collect Phys.Roll Spin.Deferred
open scoped Classical
namespace Release

variable {F : Type} [Field F] [DecidableEq F] {n : ℕ}
  {p s π : Fin n → ℤ} {h : Fin n → Pile F} {j i k : Fin n} {L G : Set (Fin n)}
  {a root : Fin n → Fin n} {A B C : Matrix (Fin n) (Fin n) F}
  {u v : Fin n → Fin n → F}
  {M N : (Fin n → F) →ₗ[F] (Fin n → F)}
  {d : Plate F n} {P Q : FamilyOut F (Fin n)} {t : ℕ}
  {α β : Spin.Structure (Fin n)}
  {A₀ A₁ : Ext F (Fin n → F) ≃ₗ[F] Ext F (Fin n → F)}
  {K : Form F (Fin n → F)} {z : Roll.Layer F} {S : Set (Fin n)}
  {T : Fin n → FamilyOut F (Fin n)} {b₀ b₁ b₂ : Replace.Packet F} {e : ℕ}
  {X : Set (Fin n)} {γ : Upper (Fin n)}

variable {m : Menu n}

open Branched.Rescan.Period

variable [NeZero n] {x : Cabinet F} {V : Grid F} {τ : Account n}
  {J : Matrix (Fin n) (Fin n) F}
  {H U : Type} [Fintype U] {D : Family F (Fin n) U} {R : Hubs D H}
  {Y : H → FamilyOut F (Fin n)} {W : Set H}

def logbook (x : Cabinet F) := Collect.extract (Roll.layer x)

structure Printed (m : Menu n) (root : Fin n → Fin n) (X : Set (Fin n)) (x : Cabinet F)
    (J : Matrix (Fin n) (Fin n) F) (M : (Fin n → F) →ₗ[F] (Fin n → F))
    (γ : Upper (Fin n)) (P : FamilyOut F (Fin n))
    (A₀ : Ext F (Fin n → F) ≃ₗ[F] Ext F (Fin n → F)) : Prop where
  count : (logbook x).1 = γ.nodes
  zone : γ.zone = X
  leaves : Matches m root γ
  together : ∀ i j, γ.full.together i j → currentPin n x i = currentPin n x j
  follows : ∀ i ∈ X, ∀ j ∈ X, currentPin n x i = currentPin n x j → γ.full.together i j
  kept : Upper.Kept (Branched.orderTag n (logbook x)).Known false 0 γ root
    (leafPrice n x) (evalAt n x.1.1.1.2) (Front.paint n x.1.1) P A₀
  samples : Samples X A₀ (fun i => M (axis F i)) (blocked (currentPin n x) J)

structure Permit (m : Menu n) (root : Fin n → Fin n) (X : Set (Fin n))
    (x : Cabinet F) : Prop where
  serves : Serves m root X
  width : (Repair.printed x).1.1 = n
  closed : ∀ i, currentPin n x i ∈ X ↔ i ∈ X
  flat : ∀ i ∉ X, (piles n x i).2.1 = 0

theorem rootbook (w : StageAt τ (fun _ => (0:Fin n)) x V J M) :
    Roots τ.root (currentPin n x) (shade n x) (evalAt n x.1.1.1.2) (piles n x) J M := by
  obtain ⟨_,_,_,_,_,a,t,v,_⟩ := w.listed
  rw [v]
  refine ⟨fun i => by simp [Wedge.home,a.own],t.alt,w.matrix.2.1,t.inject,
    t.trees,?_,t.valid,t.parity⟩
  obtain ⟨P,q⟩ := t.shelves
  intro i r
  have f : {j | Wedge.home a j = i} = {j | a.ofAxis j = a.ofAxis i} := by
    ext j
    exact (show Wedge.home a j = i ↔ a.ofAxis j = a.ofAxis i from by rw [← home_iff,r])
  rw [f]
  have w := q (a.ofAxis i)
  rw [show a.hub (a.ofAxis i) = i from r] at w
  exact ⟨_,w⟩

set_option maxHeartbeats 1000000 in
theorem Permit.read (r : Permit m τ.root X x)
    (w : StageAt τ (fun _ => (0:Fin n)) x V J M)
    (v : ∀ k, currentPin n x k = k →
      Shelf (Front.paint n x.1.1) (evalAt n x.1.1.1.2) (piles n x) k (part (currentPin n x) k) (T k)) :
    ∃ γ P A₀, Printed m τ.root X x (Uncut.change J M) M γ P A₀ ∧
      Parallel P (Join T (centers (currentPin n x) X)) := by
  have t := rootbook w
  let g := currentPin n x
  have y : g ⁻¹' centers g X = X :=
    Set.ext (fun i => (and_iff_left (t.fixed i)).trans (r.closed i))
  have u := shown r.width w.typed
  have f : Covers (Roll.layer x) g (evalAt n x.1.1.1.2) (piles n x) (centers g X) := by
    refine ⟨u.size,fun i _ => u.head i,fun i _ => u.price i,fun i _ => u.saved i,?_⟩
    intro i l
    exact r.flat _ (fun z => l ⟨(r.closed _).mpr z,t.fixed _⟩)
  have past (j) (_ : j ∈ centers g X) : Past (piles n x) (leafPrice n x)
      (evalAt n x.1.1.1.2) j (part g j) := by
    intro i h
    rw [leafPrice,startPrices,show currentPin n x i = j from h]
    exact ⟨t.valid _,rfl⟩
  have base (j) (_ : j ∈ centers g X) (i) (h : i ∈ part g j) :
      savedName (piles n x i) j.val 0 = (τ.root i).val := by
    have a := w.tolls.1 i
    change savedName (piles n x i) ((Repair.printed x).2.1 i.val) 0 = _ at a
    rwa [w.typed i,show currentPin n x i = j from h] at a
  obtain ⟨l,_⟩ := Release.records (T:=T) (b₀:=Collect.start (Roll.layer x))
    r.serves (Retie.sign_odd (shade n x)) f (fun k h => v _ h.2)
    (fun k h => t.trees _ h.2) past (Nat.lt_succ_self _) y.subset base
  rw [y] at l
  obtain ⟨_,γ,P,A₀,d,h,b,p,q,c,a,s⟩ := l
  change 0+γ.nodes = (logbook x).1 at d
  exact ⟨γ,P,A₀,⟨by rwa [zero_add,eq_comm] at d,h,b,p,q,c _ (.refl _),s⟩,a⟩

theorem Permit.from_stack (r : Permit m τ.root X x)
    (w : StageAt τ (fun _ => (0:Fin n)) x V J M)
    (l : Loaded R (Front.paint n x.1.1) (evalAt n x.1.1.1.2) (piles n x) Y)
    (h : currentPin n x = Wedge.home R) (u : ∀ i, R.ofAxis i ∈ W ↔ i ∈ X) :
    ∃ γ P A₀, Printed m τ.root X x (Uncut.change J M) M γ P A₀ ∧ Parallel P (Join Y W) := by
  rw [by_center R Y X u,← h]
  refine r.read w ?_
  intro i e
  have t := l (R.ofAxis i)
  rw [h] at e ⊢
  rw [show R.hub (R.ofAxis i) = i from e,by_hub R (R.ofAxis i),show R.hub (R.ofAxis i) = i from e] at t
  exact t

end Release
end NR53.Repair.Actual.Middle.Veil
