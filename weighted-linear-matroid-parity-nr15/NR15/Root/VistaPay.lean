import NR15.Root.Bracket

set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Root.Roll
open NR53 NR15.Run Finset NR15.Root.Flag Flag.Symbol Flag.Symbol.Sheet
open NR15.Root.Index (Job)
open NR15.Root.Booth NR15.Root.Loom NR15.DP NR53.Skew Matrix Module
open NR15.Root.Flag.Wires (evaluate write)

variable {F I : Type} [Field F] [DecidableEq F] [Fintype I] [DecidableEq I]
    {i j k l a b c m n p q r h : ℕ} {d u z : Bool}
    {v : ℕ → I → F} {f g : I → F} {χ : I → Bool} {price : I → ℤ} {η : ℕ → Finset I}
    {K : Matrix I I F} {owner : I → I} {ρ : I → ℕ} {G : Finset I} {e : I → ℕ}
    {X D V R : Finset ℕ} {S T Q U : Finset I}
    {J J₁ J₂ : Net.Plan} {B : Block I F} {W : Stages I F} {Y : Sequence I F}

variable {w : Rack I F}

open DNS DNS.Spine
open NR15.Root.Index (Schema device)
variable {v₁ : Seed F} {f₁ : Mem F} {pre : Leads F} {C : Wires.Code F}
    {Δ : Mem F × Grid F} {j₀ k₀ : I}

variable (store₀ : Stored K owner e χ v₁) (token : ∀ i, f₁ (e i) = f i)
  (rd : Reading pre a b w.wire w.pegs w.vec e χ)
  (s : Framed w) (s₁ : Stars K owner) (p₀ : Painted w K f χ price b)

variable {z₀ : Strip} {y : Vista} (st : StripAt w z₀) (vs : VistaAt w K f y)
    (g₀ : Gauged w K f Δ)

variable {lo hi : ℕ}

abbrev Window := Strip × (ℕ × ℕ) × ℕ × ℕ
abbrev Piece := (Window × Stack) × Mem ℕ

def view (x : Window) := picture x.1 x.2.1.1 x.2.1.2 x.2.2.1 x.2.2.2
def fuel (x : Window) := 2*len x.1 + x.2.2.1

def form (x : Piece) : Vista :=
  let z := x.1.1.1
  let r := x.1.1.2.2.1
  (((len z,r),(min (x.1.1.2.1.1+1) (len z),x.1.1.2.2.2)),
    (tab r (len z) (fun j => if decide (1 < j) && color z (ptr z j)
      then x.2 (anchor z j) else r),x.1.2.2),
    tab false (2*len z) (shading z x.1.1.2.1.1 x.1.1.2.1.2),
    tab (0,0) r (spanPair z x.1.2))

theorem quick_chosen :
    Quick F (fun x : Window => len x.1) (fun x => chosen x.1 (len x.1)) := by
  exact payScan (by circuit) (by circuit)
    (show Fixed F (fun x : (Window × ℕ) × Stack =>
      if emit x.1.1.1 x.1.2 then x.2.push x.1.2 else x.2) by circuit)
    (Quick.unit _) (fun _ => by simp)

theorem quick_inverse :
    Quick F (fun x : Window × Stack => x.2.1) (fun x => inverse x.2) := by
  exact payScan (by circuit) (by circuit)
    (show Fixed F (fun x : ((Window × Stack) × ℕ) × Mem ℕ =>
      store x.2 (x.1.1.2.2 x.1.2) x.1.2) by circuit)
    (Quick.unit _) (fun _ => by simp)

set_option maxHeartbeats 1000000 in
theorem quick_form :
    Quick F (fun x : Piece => fuel x.1.1) form := by
  have q := Index.tabQuick
    (show Fixed F (fun x : Piece => len x.1.1.1) by circuit)
    (show Fixed F (fun x : Piece => x.1.1.2.2.1) by circuit)
    (show Fixed F (fun x : Piece × ℕ =>
      if decide (1 < x.2) && color x.1.1.1.1 (ptr x.1.1.1.1 x.2)
      then x.1.2 (anchor x.1.1.1.1 x.2) else x.1.1.1.2.2.1) by circuit)
  have u := Index.tabQuick
    (show Fixed F (fun x : Piece => 2*len x.1.1.1) by circuit)
    (show Fixed F (fun _ : Piece => false) by circuit)
    (show Fixed F (fun x : Piece × ℕ =>
      shading x.1.1.1.1 x.1.1.1.2.1.1 x.1.1.1.2.1.2 x.2) by circuit)
  have v := Index.tabQuick
    (show Fixed F (fun x : Piece => x.1.1.2.2.1) by circuit)
    (show Fixed F (fun _ : Piece => ((0:ℕ),(0:ℕ))) by circuit)
    (show Fixed F (fun x : Piece × ℕ =>
      spanPair x.1.1.1.1 x.1.1.2 x.2) by circuit)
  exact (Quick.fixed _ (show Fixed F (fun x : Piece => ((len x.1.1.1,x.1.1.2.2.1),
      (min (x.1.1.2.1.1+1) (len x.1.1.1),x.1.1.2.2.2))) by circuit)).pair
    (((gather q (fun x => by unfold fuel; omega)).pair (Quick.fixed _ (by circuit))).pair
    ((gather u (fun _ => Nat.le_add_right ..)).pair (gather v (fun _ => Nat.le_add_left ..))))

theorem quick_picture : Quick F fuel view := by
  let u := fun x : Window => (x,chosen x.1 (len x.1))
  have q : Quick F fuel u := (Quick.fixed _ (by circuit)).pair
    (gather quick_chosen (fun x => by unfold fuel; omega))
  have r : Quick F fuel (fun x => (u x,inverse (u x).2)) := q.pair
    (Paid.seq q (quick_inverse.app (a:=u) (Quick.unit _) (fun x => by
      have p : (u x).2.1 ≤ len x.1 := Stack.take_len .. 
      exact le_trans (Nat.cast_le.mpr (p.trans (show len x.1 ≤ fuel x by unfold fuel; omega)))
        (le_add_of_nonneg_right zero_le_one))))
  exact r.seq quick_form (fun _ => rfl)

end NR15.Root.Roll
