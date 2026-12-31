module

public import AnomalousScaling.Interfaces.WeightedChain
public import AnomalousScaling.Interfaces.WeightedChildren
public import AnomalousScaling.Interfaces.WeightedMoments
import AnomalousScaling.Weighted.Children.Insertion
import AnomalousScaling.Weighted.Leaf.Lemma
import AnomalousScaling.Weighted.Moments.Bounds
import AnomalousScaling.Weighted.Moments.Cells
import AnomalousScaling.Weighted.Moments.Pure
import AnomalousScaling.Weighted.RootCor.Corollary
import AnomalousScaling.Weighted.Tree.Estimate

/-! # Unconditional weighted estimates of AZ §8 -/

public section

namespace AnomalousScaling.Weighted

/-- Lemma `l.wt.leaf`. -/
theorem l_wt_leaf : AnomalousScaling.Interfaces.wtLeafStmt := wtLeaf

/-- Proposition `p.wt.children`. -/
theorem p_wt_children : AnomalousScaling.Interfaces.WeightedChildrenStmt := wtChildren_of_if p_wt_tree l_wt_leaf


/-- Theorem `t.wt.moments`, part (b). -/
theorem t_wt_moments_b : AnomalousScaling.Interfaces.WeightedMomentsBStmt := weightedMomentsB_of_if l_wt_leaf p_wt_tree

/-- Theorem `t.wt.moments`, part (c). -/
theorem t_wt_moments_c : AnomalousScaling.Interfaces.WeightedMomentsCStmt := weightedMomentsC_of_if l_wt_leaf p_wt_tree

end AnomalousScaling.Weighted
