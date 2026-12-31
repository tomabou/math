import Rank2.OnlineLocal.Shape

/-! An output-sensitive lexicographic traversal of the live keys. -/
set_option autoImplicit false
namespace Rank2.OnlineLocal.Sparse.Node
open Online Online.Address
variable {A I : Type}

/-- Prepend the visited leaves to an existing tail. No list concatenation
is used by the executable traversal. -/
def scan : Node A → List A → Run (List A)
  | nil, t => .step t 4
  | leaf v, t => .step (v::t) 8
  | fork l r, t =>
    let g := scan r t
    let f := scan l g.val
    ⟨f.val, f.work+g.work+16, max f.peak g.peak⟩

theorem scan_val (s : Node A) (t : List A) : (s.scan t).val = s.elems ++ t := by
  induction s generalizing t with
  | nil | leaf => rfl
  | fork l r hl hr => simp only [scan,hl,hr,elems,List.append_assoc]

namespace Shape
variable [Address I] {h b : ℕ} {t : Node I} {i j : I}

theorem lookup (ht : Shape h b t) (hl : b ≤ key i) (hr : key i < b+2^h) :
    (read (cuts h) (key i-b) t).val.isSome = true ↔ i ∈ t.elems := by
  induction ht with
  | nil => simp [elems]
  | leaf hk =>
    simp only [pow_zero] at hr
    simp [read,cuts,Run.step,point,elems]
    exact inj (by omega)
  | @fork h b l r h₁ h₂ _ ih₁ ih₂ =>
    rw [pow_succ] at hr
    simp only [cuts,read,left,right,elems,List.mem_append]
    split
    · have hh : i ∉ r.elems := by intro h;have := h₂.interval h; omega
      simpa only [hh,or_false] using ih₁ hl (by omega)
    · have hh : i ∉ l.elems := by intro h;have := h₁.interval h; omega
      simpa only [hh,false_or,Nat.sub_sub] using ih₂ (by omega) (by omega)

theorem scan_cost (ht : Shape h b t) (v : List I) :
    (t.scan v).work ≤ 16+64*(h+1)*t.elems.length ∧ (t.scan v).peak = 0 := by
  induction ht generalizing v with
  | nil => exact ⟨by simp [scan,Run.step,elems],rfl⟩
  | leaf _ => exact ⟨by simp [scan,Run.step,elems],rfl⟩
  | @fork h b l r hl hr hp ihl ihr =>
    have hk : 0 < l.elems.length + r.elems.length := by
      rcases hp with hp|hp
      · exact Nat.add_pos_left (hl.inhabited hp) _
      · have := hr.inhabited hp;omega
    obtain ⟨h₁,e₁⟩ := ihl (r.scan v).val
    obtain ⟨h₂,e₂⟩ := ihr v
    simp only [scan,e₁,e₂,elems,List.length_append,max_self,and_true]
    rw [Nat.mul_add _ (h+1) 1,Nat.mul_one,Nat.add_mul,Nat.mul_add]
    omega

theorem listed [DecidableEq I] (ht : Shape h b t) :
    (t.scan []).val = Online.ordered t.elems.toFinset := by
  rw [scan_val,List.append_nil]
  apply List.Perm.eq_of_pairwise (le := fun i j => key i < key j)
    (fun _ _ _ _ h h' => (lt_asymm h h').elim) ht.ordered (Online.pairwise_ordered _)
  exact (List.perm_ext_iff_of_nodup ht.nodup (Online.nodup_ordered _)).mpr (by simp)

end Shape
end Rank2.OnlineLocal.Sparse.Node
