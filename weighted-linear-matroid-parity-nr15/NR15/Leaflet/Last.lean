import NR15.Leaflet.Branch

set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Leaflet

open NR53 NR53.Front Skew Skew.Hubs Wedge Spin Phys Reader Collect
open NR53.Repair NR53.Repair.Actual NR53.Repair.Actual.Middle
open NR15.Ridge NR15.Tower Finset
open scoped Classical
variable {F : Type} [Field F] [DecidableEq F] {n k l m w r e o t u : ℕ}
  {i j x y : Fin n} {a b root : Fin n → Fin n} {h : Fin n → Pile F}
  {p s π : Fin n → ℤ} {L S : Set (Fin n)}
  {d : Plate F n} {P : FamilyOut F (Fin n)} {T : Fin n → FamilyOut F (Fin n)}
  {b₀ b₁ b₂ b₃ κ : Replace.Packet F} {z : Roll.Layer F}
  {c : Deck F n} {f : ℕ → ℕ}
variable {χ : Fin n → Bool} {K C J G D : Matrix (Fin n) (Fin n) F}
  {M N W : (Fin n → F) →ₗ[F] (Fin n → F)}
  {α β : Spin.Structure (Fin n)} {π' p' : Fin n → ℤ}
  {A₀ A₁ : Ext F (Fin n → F) ≃ₗ[F] Ext F (Fin n → F)}
  {H₀ H₁ : Form F (Fin n → F)}
  {X : Type} {τ : Reprice.Task X n}
open Phys.Reader.Collect.ByOwner
variable [NeZero n]

theorem push_last (q : AtHead z a p h S j d t) (k : Replace.Packet F) :
    ∃ v, (Collect.push z k).1 = v+1 ∧
      Old.area n (Collect.push z k) v = part a j ∧ Old.pin n (Collect.push z k) v = j := by
  have a₀ := q.entry (π:=p) (s:=p) (A₀:=LinearEquiv.refl F _)
    (b₀:=k) (Prefix.refl _)
  exact ⟨_,rfl,Old.known_area a₀,Old.known_pin a₀⟩

theorem last (u : Roots root a χ p h K M) (y : a j = j) (b : 0 < (h j).1) :
    let κ := book a (clamp (part a j) p) h (part a j)
    ∃ v, κ.1 = v+1 ∧ Old.area n κ v = part a j ∧ Old.pin n κ v = j := by
  have g : Handoff.Inside (part a j) a := fun i k t =>
    show a i = j ↔ a k = j by rw [t]
  obtain ⟨T,r,_,_⟩ := narrow u g
  let p₁ := clamp (part a j) p
  let z := layer a p₁ h (part a j)
  have m : Covers z a p₁ h {j} := seen (a:=a) (L:=part a j) (S:={j}) (fun _ => Iff.rfl) p₁ h
  have w : ¬∀ i, a i ∈ ({j} : Set (Fin n)) → (h i).2.1 = 0 :=
    fun f => b.ne' ((u.valid j).head.mpr (f j y))
  obtain ⟨b₀,i,v,l,b₁⟩ := m.choose w
  have sz := less i m.size ((m.head i v).trans b₁.symm) (by rw [(m.old i v).height];exact l)
  change a i = j at v
  rw [v] at b₁
  change ∃ k, (walk (Roll.depth z+1) z (Collect.start z)).1.1 = k+1 ∧ _
  simp only [book,Collect.extract,Collect.result,show layer a (clamp (part a j) p) h (part a j) = z from rfl,step b₀]
  cases r j ⟨y,y⟩ with
  | flat _ _ q _ => exact (b.ne' (q _ y)).elim
  | high u₀ _ _ x y₀ c _ _ _ _ =>
    have v₀ : AtHead z a p₁ h {j} j _ _ := ⟨m,rfl,u₀,b₁,x,y₀,c⟩
    have q := v₀.rest.quiet (fun i t => (t.2 t.1).elim)
    obtain ⟨e,k₀⟩ : ∃ e, Roll.depth z = e+1 := ⟨Roll.depth z - 1,by omega⟩
    rw [k₀,done q]
    exact push_last v₀ _

end NR15.Leaflet
