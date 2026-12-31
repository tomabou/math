import Rank2.Large.Payload

/-! Convert a reported support into a numerical witness at the
current time. The chosen coordinates belong to the original
alphabet, which prevents iterated bit-height inflation. -/
set_option autoImplicit false
noncomputable section
namespace Rank2.Large
open Matrix Finset Module Run Code Scheme Transfer Pencil Polynomial

variable {d m a b h k s l n w H G v f q t N : ℕ} {I J K O : Type} [Field K] [DecidableEq K]
  [Fintype I] [Online.Address I] [Fintype J] [Online.Address J] [Fintype O] [Online.Address O] [DecidableEq I] [DecidableEq J]
  {g : Gauge K} {z : Fin d → K} {L : Matrix O (Line m) K} {Y : Cache.Data J (Line m) K s}
  {S : Finset (Fin m)} {r : MM.Product J (Line m) (Fin s)}
  {C D : Matrix (Line m) (Line m) K} {R : Matrix (Line m) J K} {x : Fin S.card → K}

omit [Fintype O] [Online.Address O] [Fintype J] [Online.Address J] [DecidableEq J] [DecidableEq K] in
theorem Contact.Good.full (hx : Good (L*(axis K S)ᵀ) (localM S C) (localM S D) (axis K S*R) x) :
    Good L C D R (inflate S x) := by
  have hr := extend_shift (of_regular hx.first)
  refine ⟨hr.regular,(extend_shift (of_regular hx.second)).regular,fun he => hx.nonzero ?_⟩
  rw [hr.res_eq] at he
  simpa only [extendM,Matrix.mul_assoc] using he

namespace Site
variable {P Q : ℕ[X]} {α : Site m I J} {X : Snapshot α K}

def obtainPoint (k : Scheme n w H G) (u : Contact.Aligner d q w P) (t : Tester d m a Q)
    (α : Site m I J) (S : Finset (Fin m)) : Code (α.Payload d s O) (Point S.card) :=
  (payload k α S).seq (Contact.locate k u t)

def pointWork (q n w N s f a : ℕ) := payloadWork q w N s f + Contact.work q n w a f N
def pointPeak (P Q : ℕ[X]) (d b h q n H G v N : ℕ) :=
  let e := payloadHeight n H G v h N
  max e (Contact.high P Q d b e q n H G N)


theorem obtain_ok (k : Scheme n w H G) (u : Contact.Aligner d q w P) (T : Tester d m a Q)
    (hz : Stage.Alphabet g b z) (hx : X.Ready g h n)
    (hl : Residual.Limits r g X.Rᵀ N v t l)
    (hy : Residual.Holds g N v X.Rᵀ X.N α.Z (space X.Rᵀ α.W) Y)
    (he : Small g h L) (hs : S.card*2 ≤ q) (hn : q ≤ n) (hN : q ≤ N)
    (hf : Fintype.card O ≤ f) (hfail : ¬ Passive L X.center X.right S) :
    ∃ x, Contact.Good L X.center X.prior X.right (inflate S x) ∧ (∀ i, x i ∈ Set.range z) ∧
      Meets ((obtainPoint k u T α S).run (height g) (L,z,X.frame,Y.tape))
        x (pointWork q n w N s f a) (pointPeak P Q d b h q n H G v N) := by
  obtain ⟨h₁,h₂,h₃,h₄,h₅⟩ := payload_ok k hx hl hy he ((line_size _).le.trans hs) hn hf z
  have hm : S.card ≤ m := (card_le_univ S).trans (Fintype.card_fin _).le
  obtain ⟨x,hx',hy',hw⟩ := Contact.locate_ok k u T hz h₁ h₂ h₃ h₄ hm hs hn hN hf
    hl.rows (fun he => hfail (passive_short.mpr he))
  exact ⟨x,hx'.full,hy',seq_meets h₅ hw⟩

end Site
end Rank2.Large
