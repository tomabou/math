import NR15.Cone.Lamp
import NR15.Tier.ArPlan
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Firth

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

open NR53.Phys.Bands NR53.Phys.Reader.Collect NR53.Branched.Reduce NR53.Branched.Rescan.Period
open NR53.Postorder NR53.Postorder.Split NR53.Postorder.Split.Pages
open NR53.Contacts.Remap NR53.Branched.Refill
variable {f g : Replace.Packet F} {μ : Fin n → Prop} {Q : ℕ} {grid : Grid F}


open NR15.Cedar
variable {D₁ : Postorder.Split.Table} {p₀ : Mem ℕ}

theorem restore (s : Splice.Sound n (g,D₁,p₀))
    (t : Laurel.Preserved n (proxy x f) (proxy x g) (Pine.plain n f (fun _ => False))) :
    Splice.Sound n (boundPacket n f,D₁,p₀) := by
  have w (k) (h : k < f.1) : Laurel.Same n (proxy x f) (proxy x g) k :=
    t.same _ ⟨h,fun ⟨_,_,v⟩ => v⟩
  have p (k) (h : k < f.1) : (f.2.1.2 k).1 = (g.2.1.2 k).1 := (w k h).pin
  have e : f.1 = g.1 := t.count
  have b : Runs.Blocks f.1 (fun o => (g.2.1.2 o).1) D₁ := by rw [e];exact s.blocks
  refine ⟨rfl,b.rename id p,?_⟩
  intro k h o l u i d r c
  have q : o < f.1 := u.trans_le (b.upper h)
  have r' : i ≠ (g.2.1.2 o).1 := (p o q) ▸ (show i ≠ (f.2.1.2 o).1 from r)
  have d' : i < g.2.1.1 := s.width.symm ▸ (show i < n from d)
  have c' : g.2.2 o i ≠ 0 := (show f.2.2 o i = g.2.2 o i from (w o q).col ⟨i,d⟩) ▸ (show f.2.2 o i ≠ 0 from c)
  have a : p₀ (k*g.2.1.1+i) = o := s.tracks k h o l u i d' r' c'
  rw [show g.2.1.1 = n from s.width] at a
  exact a

theorem origin (a : Cone.Exact n x f)
    (b : Archived (Branched.layout τ) α q x false f)
    (c : ReaderReady n z x f)
    {β : Spin.Structure (Fin n)} {q' : Fin n → ℤ}
    (r : Replayed β q' x (Retie.next n f x.2) A₀) :
    Splice.Sound n (boundPacket n f,(press n x f).2.2) := by
  obtain ⟨_,_,_,u,_⟩ := b.stored
  exact restore (g:=Retie.next n f x.2) c.sound
    (Pine.retained ⟨_,_,_,_,_,b.length,u⟩ r (Cone.initial a _))


end NR15.Firth
