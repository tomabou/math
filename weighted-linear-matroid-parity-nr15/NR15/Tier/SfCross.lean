import NR15.Tier.SeBridge

set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR53.Repair.Actual.Middle.Veil

open Matrix Finset Skew Skew.Hubs Front Wedge Wedge.Spin Phys Classical
open Phys.Reader Phys.Reader.Collect.ByOwner Branched Branched.Refill
open Ordinary Phase NR53.Repair.Actual.Forest
open Postorder Postorder.Split Contacts.Remap Observed
open Substitute.Pool Phys.Uncut Phys.Uncut.Timeline.Track
open NR15 NR15.Radius
variable {F : Type} [Field F] [DecidableEq F] {r p h n m l o j d W : ℕ}
  {T : Selection r} {book : Layout p T n}
  {C K G D : Matrix (Fin n) (Fin n) F}
  {M N : (Fin n → F) →ₗ[F] (Fin n → F)} {g : Fin n → Fin n}
  {z : Cabinet F} {x y : Tableau F} {κ κ' : Replace.Packet F}
  {O : Form F (Fin n → F)}
  {α β γ : Spin.Structure (Fin n)} {π P Q : Fin n → ℤ}
  {side : Fin n → Bool} {Y : FamilyOut F (Fin n)}
  {A A₀ A₁ B : Ext F (Fin n → F) ≃ₗ[F] Ext F (Fin n → F)}
  {heads labels : Mem ℕ} {i k : Fin n}
variable [NeZero n] {w : Review.Data F} {solver : Sparse.Input F → Sparse.Stage F}
  {issuer : Issuer F} {op : Sparse.Diagonal F}

open NR15.Small.Screen.Dual.Terminal NR15.Small.Screen.Dual.Forecast.Sprint
open NR15.Reel NR15.Log NR15.Shoal
open NR53.Phys.Reader.Collect.Balance

variable {ι : Type*} {δ : ℝ} {u : ι → Review.Data F}
  {a₀ b₀ h₀ n₀ t₀ k₀ W₀ : ι → ℕ}
  {T₀ : ι → ℝ}

variable {root f : Fin n → Fin n} {σ π₀ : Fin n → ℤ} {X : Set (Fin n)}
  {mates : Mem ℕ} {b c : Bool}

variable {a : Fin n → Fin n} {p₀ : Fin n → ℤ} {L : Set (Fin n)}
  {u : Fin n → Fin n → F} {h₁ : Fin n → Pile F} {μ : Mem Bool}

variable {J : Matrix (Fin n) (Fin n) F} {fees inc : Mem ℤ}

variable {file : Refill.File F} {pin : Fin n → Fin n}
  {G₀ : Fin n → FamilyOut F (Fin n)} {R : ℕ} {Z : Grid F} {out : Rescan.Renew.Raise.Done F}

variable {J₀ : Matrix (Fin n) (Fin n) F}
open Branched.Rescan.Renew

variable {D₀ D₁ : Matrix (Fin n) (Fin n) F} {Y₀ Y₁ : FamilyOut F (Fin n)} {W' : (Fin n → F) →ₗ[F] (Fin n → F)}



def ScopeEq (X : Set (Fin n)) (g : Fin n → Fin n) (K J : Matrix (Fin n) (Fin n) F) :=
  ∀ i ∈ X, ∀ k ∈ X, g i = g k → K i k = J i k

theorem raised (m : ScopeEq X g C J) (v : Block X G) (e : Internal g G) :
    ScopeEq X g (transport G C) (transport G J) := by
  intro i h j k t
  rw [transport,transport,Matrix.mul_apply,Matrix.mul_apply]
  refine sum_congr rfl fun l _ => ?_
  by_cases a : G j l = 0
  · simp [a]
  congr 1
  rw [Matrix.mul_apply,Matrix.mul_apply]
  refine sum_congr rfl fun r _ => ?_
  by_cases b : G i r = 0
  · simp [b]
  have w {i j} (x : i ∈ X) (y : G i j ≠ 0) : j ∈ X :=
    (v.side y).elim (fun z => z ▸ x) And.right
  rw [m r (w h b) l (w k a) ((e i r b).symm.trans (t.trans (e j l a)))]

namespace LocalFolio

variable (s : LocalFolio file β X root π P B J pin G₀)
include s

theorem inside (e : i ∈ X) : pin i ∈ X ∧ pin (pin i) = pin i := by
  obtain ⟨γ,Y,v,k⟩ := s.parts
  have q := v.zone.trans s.zone
  exact (show pin i ∈ centers pin γ.zone from k.split.inside _ (q.symm ▸ e)) |> fun b =>
    ⟨q ▸ b.1,b.2⟩

theorem on_part (e : i ∈ X) (a : pin i = i) : part pin i ⊆ X := by
  obtain ⟨γ,Y,v,k⟩ := s.parts
  rw [← s.zone,← v.zone] at e ⊢
  exact k.split.closed ⟨e,a⟩

theorem at_pin (e : i ∈ X) (a : pin i = i) :
    Refill.Branch file J (restricted X root) π P file.count B i (part pin i) (G₀ i) := by
  obtain ⟨γ,Y,v,k⟩ := s.parts
  exact k.part _ ⟨(v.zone.trans s.zone).symm ▸ e,a⟩

theorem same (u : i ∈ X) (v : k ∈ X) : pin i = pin k ↔ β.together i k := by
  obtain ⟨γ,Y,w,t⟩ := s.parts
  rw [← s.zone,← w.zone] at u v
  exact (t.split.same i u k v).trans (w.same _ _)

theorem branch (u : i ∈ X) (v : Contained g β) :
    ∀ j, pin j = pin i → j ∈ X ∧ g j = g i := by
  intro j h
  have t := s.on_part (s.inside u).1 (s.inside u).2 (show j ∈ part pin (pin i) from h)
  exact ⟨t,v _ _ ((s.same t u).mp h)⟩

theorem cover : Contained pin β := by
  intro i j h
  obtain ⟨u,v⟩ := Structure.member h
  exact (s.same (s.zone ▸ u) (s.zone ▸ v)).mpr h

theorem cross (v : Contained g β) (u : Built b β π P σ Y B)
    (w : ∀ i ∈ X, N (axis F i) = mat B (axis F i))
    (e : J = physical (forestForm O B)) (l : ScopeEq X g J (Uncut.change K N))
    (h : i ∈ X) (a : k ∈ X) (j : g i = g k) (d : pin i ≠ pin k) :
    K i k = physical O i k := by
  have m := local_built u s.cover
  have f := (mat_bij u.operator (vac_ne u.confined.one)).1
  obtain ⟨x,t,q⟩ := m.preimage f i
  obtain ⟨y,r,c⟩ := m.preimage f k
  have z : x ⬝ᵥ Uncut.change K (mat B) *ᵥ y = x ⬝ᵥ Uncut.change (physical O) (mat B) *ᵥ y := by
    apply t.local_eq r
    intro b x' a' y'
    have b' := s.branch h v _ x'
    have d' := s.branch a v _ y'
    have p : ¬ β.together b a' := fun t => d ((show pin b = pin i from x').symm.trans
      ((s.same b'.1 d'.1).mpr t |>.trans y'))
    have g₀ := l b b'.1 a' d'.1 (b'.2.trans (j.trans d'.2.symm))
    rw [e,realized O u.operator u.confined.one,Matrix.add_apply,Refill.zero_off u
      (s.zone.symm ▸ b'.1) (s.zone.symm ▸ d'.1) p,zero_add,← linear_table] at g₀
    rw [g₀]
    exact congrArg₂ (fun (x y : Fin n → F) => x ⬝ᵥ K *ᵥ y) (w b b'.1).symm (w a' d'.1).symm
  rw [t.pairing (A:=Uncut.change K (mat B)) (M:=mat B) (B:=K) r (fun _ _ _ _ => rfl),
      t.pairing (A:=Uncut.change (physical O) (mat B)) (M:=mat B) (B:=physical O) r (fun _ _ _ _ => rfl),q,c,axis_dot,axis_dot] at z
  exact (dot_axis _ _).symm.trans (z.trans (dot_axis _ _))

end LocalFolio

theorem outer_change (v : Block X G) (i) (h : i ∉ X) (j) (k : j ∉ X) :
    transport G K i j = K i j := by
  rw [← transport_change]
  change (Gᵀ *ᵥ axis F i) ⬝ᵥ K *ᵥ (Gᵀ *ᵥ axis F j) = _
  rw [source_row v h,source_row v k,axis_dot]
  exact dot_axis (K i) j

theorem fixed_region (v : Region X root f g) (a : Phys.Tree K (restricted X root) h₁ i L u)
    (q : L ⊆ X) : Phys.Tree K root h₁ i L u := by
  induction a with
  | @leaf _ j _ _ k t b z y =>
    refine .leaf k (fun i => ?_) b z y
    rw [t,restricted,restricted,ite_eq_left (q k)]
    split
    · rfl
    rename_i h
    exact iff_of_false (fun c => h (c.symm ▸ v.label _ (q k)))
      (fun c => v.leaves _ h (c.symm ▸ v.label _ (q k)))
  | node k t b c _ w y ih => exact .node k t b c (fun _ h => ih _ h ((b _ h).trans q)) w y

end NR53.Repair.Actual.Middle.Veil
