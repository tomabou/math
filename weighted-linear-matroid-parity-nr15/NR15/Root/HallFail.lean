import NR15.Root.HallReview

set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Root.Hall
open NR53 NR15.Run NR15.Root.Hollow NR15.Root.Fieldwork Finset NR15.Root.Flag
open NR15.Root.Index (Job)
open NR15.Root.DNS NR15.Root.DNS.Spine NR15.Root.DNS.RangeCheck NR15.DP NR53.Skew Matrix Module Schur
variable {I F : Type} [Field F] [DecidableEq F] [Fintype I] [DecidableEq I]
    {K B : Matrix I I F} {P V R : Finset ℕ} {A C : Columns F} {a b c d : Col F}
    {v : ℕ → I → F} {Y : ℕ → Finset I} {t : Bool → I}
    {S T U Q X Z : Finset I} {i j k : ℕ} {l m r : I} {α β : Bool}
    {x y z g f : I → F} {h : I → I} {ρ : I → ℕ}
    {L M N : Flag.Sequence I F} {u : Flag.Note I F}

variable {o : Role I F} {e : ℕ → Role I F}
open Role

variable {E J D H : Finset ℕ} (w : Trial K h ρ S U R V e t)
include w

theorem Trial.sound (s : X ⊆ S) (x : Path.Choice h id X) (q : Q ⊆ U) (n : Q.card = 2)
    (b : Nonsingular K (attempt X Q t)) :
    ∃ H ⊆ R, test K V e t (incoming e) H := by
  obtain ⟨D,d,y,u⟩ := w.treat q
  obtain ⟨H,r⟩ := w.supply (J:=∅) (ρ:=ρ) empty_seed x s d
  rw [← y] at b
  obtain ⟨v,p,z⟩ := w.preview r (u.trans n) b
  obtain ⟨J,h,m,_⟩ := Tilt.Owned.up
    (w.review (P:=∅) empty_seed r (fun _ m => False.elim (notMem_empty _ m)) z)
    r.sub p
  exact ⟨_,h,m⟩

theorem Trial.failure (fail : ¬∃ H ⊆ R, test K V e t (incoming e) H)
    (s : X ⊆ S) (x : Path.Choice h id X) (q : Q ⊆ U) (n : Q.card = 2) :
    ¬Nonsingular K (attempt X Q t) :=
  fun b => fail (w.sound s x q n b)

end NR15.Root.Hall
