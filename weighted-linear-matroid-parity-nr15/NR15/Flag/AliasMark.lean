import NR15.Flag.WharfPay
import NR15.Flag.AliasPay
import NR15.Flag.TorchAudience
import NR15.Flag.MixGather
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Flag.Aux.Splice
open NR53 NR53.Phys NR53.Phys.Bands NR53.Front NR15.Run Finset NR15.Tier NR15.Root.DNS Numerical
open NR15.Flag.Ordered NR15.Flag.Ordered.Bottom
open scoped Classical
variable {F X : Type} [Field F] [DecidableEq F] {ι : Type} {T : ι → ℝ}
    {N k l m n : ℕ} {x : Cabinet F} {p : Level.Sound N x}
    {q q₀ : Fold.Slot x} {c d : Bool} {I : Ids}
    {G L : Grid F} {a b : Mix.Shelf} {z : Wharf.Form F}

def mark (u : Wharf.Form F) (i : ℕ) :=
  Wharf.live u (Wharf.center u.2) (i - Wharf.copy u.2 0)

def audience (u : Fold.Book F × ℕ) :=
  pushId (Torch.code u.2 false) (Torch.list (u.1,u.2,false))

theorem fixed_mark : Fixed F (fun u : Wharf.Form F × ℕ => mark u.1 u.2) := by
  let e := Fixed.var (X:=Wharf.Form F × ℕ) (F:=F)
  have g : Fixed F (fun u : Wharf.Form F × ℕ => Wharf.center u.1.2) := by circuit
  have h : Fixed F (fun u : Wharf.Form F × ℕ => u.2 - Wharf.copy u.1.2 0) := by circuit
  have a := fixed_cardAt g e.fst.fst
  have b : Fixed F (fun u : Wharf.Form F × ℕ => lowerAt u.1.1.1 (Wharf.center u.1.2)) := by circuit
  exact (e.fst.snd.pair (h.pair (b.pair a))).seq
    (show Fixed F (fun u : Wharf.Route × ℕ × ℕ × Card =>
      if u.2.2.1 = 0 then Epoch.raw u.1.1 (u.2.2.2.2 u.2.1)
      else Bundle.name u.2.2.2.1 u.2.1) by circuit)

theorem labelled (i : ℕ) :
    mark z (Wharf.copy z.2 i) = Wharf.live z (Wharf.center z.2) i := by
  unfold mark Wharf.copy
  rw [Nat.add_zero,Nat.add_sub_cancel_left]

theorem wanted (g : Torch.needed p q false q₀ c) :
    Torch.code q₀.val c ∈ Tile.names (audience (Fold.book x,q.val)) := by
  rw [audience,Mix.push,mem_insert]
  by_cases w : q₀ = q ∧ c = false
  · obtain ⟨rfl,rfl⟩ := w
    exact .inl rfl
  right
  apply Torch.include_code (p₀:=p)
  refine ⟨g.1,?_⟩
  by_cases t : q₀=q
  · exact .inr ⟨Bool.eq_true_of_not_eq_false (fun e => w ⟨t,e⟩),rfl⟩
  exact .inl t

theorem short {M : ℕ} (v : ∀ i, #(Ridge.height p i) ≤ M) :
    (audience (Fold.book x,q.val)).1 ≤ 2*M+1 :=
  Nat.succ_le_succ (Torch.short_list (q:=q) (c:=false) v)

theorem paid_audience {u : ι → Fold.Book F × ℕ} (e : Budget T)
    (h : ∀ i, ((2*(u i).1.2.1:ℕ):ℝ) ≤ T i) :
    Paid F u (audience ∘ u) T := by
  let m := (Fixed.var (X:=Fold.Book F × ℕ) (F:=F)).paid u e
  have l := (m.fst.pair (m.snd.pair ((Fixed.bit false).paid u e))).seq
    (Torch.paid_list e (fun i => h i))
  exact (m.snd.pair l).seq
    ((show Fixed F (fun u : ℕ × Ids => pushId (Torch.code u.1 false) u.2) by circuit).paid _ e)

end NR15.Flag.Aux.Splice
