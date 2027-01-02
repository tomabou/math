import NR15.Root.HiCurtain
import NR15.Root.HiTicket

set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Root.High
open NR53 Finset
open scoped Classical

namespace Logbook
open NR53 NR53.Front NR53.Phys NR53.Phys.Reader NR53.Phys.Reader.Collect NR53.Branched
open NR53.Branched.Refill NR53.Branched.Restart NR53.Wedge NR53.Repair.Actual Old NR15.Canopy
open NR53.Wedge.Spin NR15.Vote
open scoped Classical symmDiff
variable {F : Type} [Field F] [DecidableEq F] {n m d o b r p h : ℕ}
  {A : Mat F r p} {w : Fin p → ℤ} {J K : Selection p}
  {S T : Selection r} {L : Prices r h}
  {τ : Reprice.Task (Ordinary.Name p S) n}
  {i j k : Fin n} {x : Tableau F}
  {t : Replace.Packet F} {π s q : Fin n → ℤ}
  {P₀ : FamilyOut F (Fin n)}
  {A₀ : Ext F (Fin n → F) ≃ₗ[F] Ext F (Fin n → F)}
  {α : Spin.Structure (Fin n)}
  {l u : Ordinary.Answer} {v : Addr}
  {z : Depot F} {d₀ : Packing.IndexStack F} {a : Layout p S n}
  {c : Mem F} {e : Fin m ↪ Fin n}
  {y : Refill.File F} {pack : Package F}

open NR53.Wedge.Spin.Fold
variable {f g : Replace.Packet F} {θ : Bool}

open NR15.Cedar
variable {o₀ : ℕ} {X : Tableau F} {I : Set ℕ}

open NR15.Laurel
variable {R : Request F} {ν : Reprice.Task (Ordinary.Name p S) m}

local notation "depthZ" => Prod.snd (Prod.fst (Prod.fst (Prod.fst (Prod.fst z))))
local notation "identity" => Function.Embedding.refl (Fin n)

open NR53.Phase
variable {B : Matrix (Fin n) (Fin n) F}

variable [NeZero n]

open NR53.Skew NR53.Skew.Hubs Matrix
open NR53.Repair.Actual.Middle NR53.Repair.Actual.Forest
variable {D C G : Matrix (Fin n) (Fin n) F} {M N : (Fin n → F) →ₗ[F] (Fin n → F)}
  {K₀ : Grid F} {root : Fin n → Fin n}

variable {H : Form F (Fin n → F)} {b₀ : ℕ}

structure Duplicate (n : ℕ) (f g : Replace.Packet F) : Prop where
  len : f.1 = g.1
  name : ∀ k < f.1, (f.2.1.2 k).1 = (g.2.1.2 k).1
  item : ∀ k < f.1, ∀ i ∈ Old.area n f k, Cedar.item f k i.val = Cedar.item g k i.val

theorem same (n : ℕ) (f : Replace.Packet F) : Duplicate n f f :=
  ⟨rfl,fun _ _ => rfl,fun _ _ _ _ => rfl⟩

theorem duplicate (v : Passage n f g {k | k < f.1}) (w : Marked n g g.1) :
    Duplicate n g f := by
  refine ⟨v.len.symm,?_,?_⟩
  · intro k e
    obtain ⟨i,p,_⟩ := w.named k e
    have q := e.trans_eq v.len.symm
    rw [← v.group k q] at p
    exact congrArg (fun x : Entry F => x.1) (v.identical k q i p).symm
  intro k e i p
  have q := e.trans_eq v.len.symm
  rw [← v.group k q] at p
  exact (v.identical k q i p).symm

structure Panorama (n : ℕ) [NeZero n] (d : ℕ) (x : Cabinet F)
    (f g t : Replace.Packet F) : Prop where
  left : Face n d f
  right : Face n d g
  dup : Duplicate n g t
  book : Catalog n x g
  pass : Passage n f g {k | k < f.1 ∧ 6 ≤ tier n f k}

namespace Source
variable (d₁ : Source A w L J S l u z x v τ B s α)
  (a₀ : Branched.Full A w L J S l (z,x,v) d₀)
  (b₁ : Branched.anchored z) (c₀ : Masks u J S) (e₀ : Tight A w L J S J S)
local notation "o₁" => office r p z v l u x
local notation "Y" => Prod.fst o₁
local notation "t₀" => Restart.normalized z x
local notation "R₀" => bundle n r p z v l u x
local notation "E" => Refill.File.tape Y

include d₁ a₀ b₁ c₀ e₀

theorem duplicate_new :
    Duplicate n E (R₀).2.2 := by
  obtain ⟨β,b₀⟩ := d₁.reduce.2.1
  obtain ⟨q',r',_⟩ := b₀.change d₁.reduce.1 c₀ e₀
  apply duplicate _ (d₁.post_face a₀ b₁ c₀ e₀).law.marked
  rw [(office_eq d₁.filed.length).1]
  exact Passage.crop d₁.align.align.slots (lic r'.1) (fun _ p => p)

theorem panorama (G : Guide n f (initialArchive z) x 2)
    (w₀ : Cedar.Legal n f)
    (h : ∀ i : Fin n, count (initialArchive z) i (initialArchive z).1 ≤ count f i f.1 + 2) :
    Panorama n depthZ (Branched.start (convert o₁).1 0) (Prod.snd t₀) E (R₀).2.2 := by
  obtain ⟨a,q⟩ := d₁.old_face c₀ e₀ G
  refine ⟨a,d₁.post_face a₀ b₁ c₀ e₀,d₁.duplicate_new a₀ b₁ c₀ e₀,
    d₁.catalog a₀ c₀ e₀,?_⟩
  rw [(office_eq d₁.filed.length).1]
  have v := d₁.passage c₀ e₀ G w₀
  refine ⟨v.len,v.group,?_⟩
  intro k s i m
  exact v.identical k (q.used (fun i => (shrink d₁.reduce.2.2.2.1 i).trans (h i)) s.1 s.2) i m

theorem presented (q₀ : Illustration n z x K₀ C)
    (a : Panorama n depthZ (Branched.start (convert o₁).1 0) (Prod.snd t₀) E (R₀).2.2)
    {K₁ : Grid F} (e : Uncut.Depicts depthZ
      (cut (o₁).2.2 (transfer n (Prod.snd t₀) E 6 C)) (fun i => (o₁).2.2 i.val) K₁) :
    Window.Displays n (convert o₁).1 K₁ := by
  obtain ⟨m,_,_,_,_,_,_,s⟩ := d₁.rebuild a₀ b₁ c₀ e₀
  have h : m = n := s.size.symm.trans d₁.dimensions.1
  subst m
  rw [← d₁.dimensions.2] at e
  apply display s _ e
  rw [d₁.stencil c₀ e₀,a.pass.changed a.left.law a.right.law (fun _ p e => ⟨p,e⟩),q₀.clean]

end Source
end Logbook
end NR15.Root.High
