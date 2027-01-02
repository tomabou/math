import NR53.WideLabVirtualNames
import NR53.PinsJob
import NR53.PreimageNames
import NR53.BookPromote

/-! W.9. The first workable partner found in a leaf yields a normalized response. A single new ID records the selected direction. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR53.Wedge.Recover.Virtual
open Matrix Finset Module Skew Substitute Substitute.Pool NR53.Recovery
variable {F : Type} [Field F] {N p : ℕ} {π σ : Fin N → ℤ} {i j : Fin N}
  {L U : Set (Fin N)} {w b : ℤ} {z : Fin N → F}
  {x y : Ext F (Fin N → F)} {D : Finset (Fin (p+N))}

theorem shot (u : i ∈ L) (t : i ≠ j) (r : z i ≠ 0) (π σ : Fin N → ℤ) (p : ℕ) :
    Shot (tagged F p π σ j L {tag p i}) j z 0 ((z i)⁻¹ • axis F i) := by
  have h := tip u t r π σ
  refine ⟨⟨_,_,basisElt F i * basisElt F j,-z i,neg_ne_zero.mpr r,
    Or.inr ⟨i,u,t,rfl,rfl,rfl,rfl,?_⟩⟩,h.clear,h.unit⟩
  simp only [blade,zero_smul,zero_add,map_smul,mul_smul_comm,smul_smul,
    neg_mul,mul_inv_cancel₀ r,neg_smul,one_smul,basisElt]
  rw [gen_swap,neg_neg]

/-! W.9. The search scans the local axis list supplied by the cut. It need not inspect other leaves or compare whole vectors. -/
section
variable [DecidableEq F] {v : Mem F} {a : Ids} {k t : ℕ}

def probe (a : Ids) (v : Mem F) :=
  scan 0 fun k i => if v (a.2 k) = 0 then i else a.2 k

def partner (a : Ids) (v : Mem F) := probe a v a.1

def packet (p : ℕ) (a : Ids) (v : Mem F) : Recovery.Labels.Raw F ℕ :=
  let i := partner a v
  (((0,0),(false,p+i,i),0),v)

def reply (p : ℕ) (a : Ids) (v : Mem F) : Recovery.Labels.Return F :=
  Recovery.Labels.terminal (packet p a v)

theorem hit (e : v (a.2 k) ≠ 0) (u : k < t) :
    ∃ i < t, probe a v t = a.2 i ∧ v (a.2 i) ≠ 0 := by
  induction t with
  | zero => omega
  | succ t ih =>
    rw [probe,scan]
    split
    next n =>
      have w : k < t := Nat.lt_of_le_of_ne (Nat.le_of_lt_succ u)
        (fun h => e (h.symm ▸ n))
      obtain ⟨i,b,y,s⟩ := ih w
      exact ⟨i,Nat.lt_succ_of_lt b,y,s⟩
    next n =>
      exact ⟨t,Nat.lt_succ_self _,rfl,n⟩

/-! W.9. Exactly the two-axis response named by the single partner bit is returned to the parent. -/
theorem found (r : Query π σ j L w b (atN N v))
    (u : NR53.Names a (fun i : ↥L => i.val.val)) :
    ∃ i ∈ L, i ≠ j ∧ partner a v = i.val ∧ atN N v i ≠ 0 := by
  obtain ⟨k,h⟩ := Function.ne_iff.mp r.nonzero
  obtain ⟨l,s,t⟩ := u.member ⟨k,(r.supported k h).1⟩
  have q : v (a.2 l) ≠ 0 := by rw [t];exact h
  obtain ⟨g,d,y,e⟩ := hit q s
  obtain ⟨i,b⟩ := u.get g d
  have z : atN N v i.val ≠ 0 := by
    change v i.val.val ≠ 0
    rw [b]
    exact e
  exact ⟨i.val,i.property,(r.supported _ z).2.1,y.trans b.symm,z⟩

theorem answer (r : Query π σ j L w b (atN N v))
    (u : NR53.Names a (fun i : ↥L => i.val.val)) (p : ℕ) :
    Book.responseTo (tagged F p π σ j L) j v (reply p a v) := by
  obtain ⟨i,d,e,f,g⟩ := found r u
  have h : (packet p a v).1.2.1.2.1 = (tag p i).val := congrArg (p+·) f
  obtain ⟨q,y⟩ := Recovery.Labels.terminal_value (a:=packet p a v) (tag p i) i h f
  rw [Book.responseTo,reply,q,y]
  exact shot d e g π σ p

/-! W.9. The variable-length part of a virtual leaf call is just one scan of its own axis list. -/
section
variable {I : Type*} {T : I → ℝ}

abbrev Input (F : Type) := ℕ × Ids × Mem F

theorem paid_reply (p : I → ℕ) (a : I → Ids) (v : I → Mem F)
    (b : Budget T) (u : ∀ i, ((a i).1:ℝ) ≤ T i) :
    Paid F (fun i => (p i,a i,v i)) (fun i => reply (p i) (a i) (v i)) T := by
  let x := fun i => (p i,a i,v i)
  have y := Fixed.var (F:=F) (X:=Input F)
  have h := Fixed.var (F:=F) (X:=(Input F × ℕ) × ℕ)
  have i := h.fst.fst.snd.fst.snd.get h.fst.snd
  have g := (h.fst.fst.snd.snd.get i).isZero.by_test h.snd i
  have r := y.snd.fst.fst.payScan (.num 0) g x b u
  have t := Fixed.var (F:=F) (X:=Input F × ℕ)
  have k := (Fixed.bit false).pair ((t.fst.fst.inc t.snd).pair t.snd)
  have f := ((Fixed.num 0).pair (.num 0)).pair (k.pair (.num 0))
  exact (Paid.input.pair r).thenFixed
    ((f.pair t.fst.snd.snd).seq Recovery.Labels.fixed_terminal) b

end

end

end NR53.Wedge.Recover.Virtual
