import FastLDMI.Blocking.Pipe.Tree.Interval

/-! The logical book of a circuit is unique. It is used only for proofs, never evaluated by the search. -/

namespace FastLDMI.Blocking.Tree
open Route Route.Pipe Route.Pipe.Memo Route.Pipe.Memo.Conveyor Route.Pipe.Memo.Conveyor.Scalar
open LDMI Micro Arms Arms.Dag Polar Finset
open MM (Result Bound tabulate)
open MM.Schur (Sq Rect Flags mask compact)
open Control Numeric Numeric.Power
open scoped Matrix symmDiff
noncomputable section

variable {K : Type} [Field K] [DecidableEq K]
  {N m n k b c t h j i r q z ℓ C G L M a : ℕ} {x : Curve.Schedule} {d : Curve.Sizes}
  {θ : MM.Kernels} {u v : Fin N} {A B : Sq K N} {S P T R U H : Finset (Fin N)}

variable {X Y : Group N K} {stack list₀ : List (Group N K)}
  {g : Fin N → Fin N} {z₀ z₁ : Physical N K} {p₀ : Fin N → K} {F : TF.Book (Fin N) K n}
  {axis : Axis (Fin N)}

namespace Group

theorem unique_book (X : Group N K)
    {F G : TF.Book (Fin N) K n} (y : TF.Good X.circuit F k) (z : TF.Good X.circuit G t) :
    F = G := by
  have a : F.arm = G.arm := by
    funext i j
    have e := List.ofFn_inj.mp ((y.run (LDMI.basis j)).symm.trans (z.run _))
    simpa [dotProduct,LDMI.basis] using congrFun e i
  have b : F.pick = G.pick := by
    funext i
    obtain ⟨s,u,h⟩ := y.exists_fetch i
    exact (y.fetch_spec i s u h).2.1.symm.trans (z.fetch_spec i s u h).2.1
  cases F;cases G;exact TF.Book.mk.injEq _ _ _ _ |>.mpr ⟨a,b⟩


def book (X : Group N K) : TF.Book (Fin N) K X.circuit.width := by
  classical
  exact if y : ∃ F : TF.Book (Fin N) K X.circuit.width, ∃ k, TF.Good X.circuit F k then
    y.choose else ⟨0,fun _ => ∅⟩

theorem book_eq {F : TF.Book (Fin N) K X.circuit.width} (p : TF.Good X.circuit F k) :
    X.book = F := by
  have h : ∃ F : TF.Book (Fin N) K X.circuit.width, ∃ k, TF.Good X.circuit F k := ⟨_,_,p⟩
  rw [book,dif_pos h]
  exact unique_book X h.choose_spec.choose_spec p

structure Suits (X : Group N K) (g : Fin N → Fin N) (A : Sq K N) (k : ℕ) : Prop where
  flag : X.book.Rule g A X.site
  good : TF.Good X.circuit X.book (TF.rate k)
  unique : TF.Unique X.circuit

theorem suits_of (p : TF.Good X.circuit F (TF.rate k)) (r : F.Rule g A X.site)
    (u : TF.Unique X.circuit) : X.Suits g A k := by
  obtain rfl := p.size
  exact ⟨(book_eq p).symm ▸ r,(book_eq p).symm ▸ p,u⟩

theorem Suits.size (h : X.Suits g A k) : X.size = X.site.zone.card := h.flag.dim

theorem Suits.congr (h : X.Suits g A k) (z : Alt B) (v : Arms.Agree A B X.site.zone) :
    X.Suits g B k := ⟨h.flag.congr z v,h.good,h.unique⟩

end Group

end
end FastLDMI.Blocking.Tree
