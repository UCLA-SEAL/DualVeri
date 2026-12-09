from dataclasses import dataclass
from typing import List, Dict
from error.Error import *
from generator.util import *

@dataclass
class Node:
    name: str
    parents: List['Node'] = None  # List of parent nodes
    op: object = None  # The operation that produces this node
    num_parents: int = 0  # Number of parents (for quick access)

    def __post_init__(self):
        if self.parents is None:
            self.parents = []

    def __equal__(self, other):
        return isinstance(other, Node) and self.name == other.name

@dataclass
class DAG:
    nodes: List[Node]

class DAGGen:
    pass

""" Create a DAG with a singlg sink node"""
class SingleSinkDAGGen(DAGGen):
    def __init__(self, n0: int, n1: int, n2: int):
        self.n0 = n0
        self.n1 = n1
        self.n2 = n2
        self.n = self.n0 + self.n1 + self.n2

        if self.n - 1 > self.n1 + 2 * self.n2:
            raise GenerationError("Cannot create a single sink DAG with the given number of nodes")
        if self.n0 < 1:
            raise GenerationError("There must be at least one source node")

    def sample_dag(self, **kwargs) -> 'DAG':
        source_nodes = [Node(name=f"Source_{i}", num_parents=0) for i in range(self.n0)]
        # Create regular nodes (not source nodes)
        other_nodes = [Node(name=f"Node_{self.n0 + i}", num_parents=1) for i in range(self.n1)]
        other_nodes.extend([Node(name=f"Node_{self.n0 + self.n1 + i}", num_parents=2) for i in range(self.n2)])
        dag = DAG(nodes=random_shuffle(other_nodes) + source_nodes)

        sink_node = dag.nodes[0]  # Start with the first node as the sink
        acceptable_nodes = [sink_node]
        for idx in range(1, self.n):
            node = dag.nodes[idx]
            if not acceptable_nodes:
                raise GenerationError("No acceptable nodes to connect to")
            child = sample_from(acceptable_nodes)
            child.parents.append(node)
            if child.num_parents == len(child.parents):
                acceptable_nodes.remove(child)
            
            if node.num_parents > len(node.parents):
                acceptable_nodes.append(node)

        dag.nodes = list(reversed(dag.nodes))  # Reverse to have sources first and sink last
        for idx in range(self.n):
            node = dag.nodes[idx]
            while node.num_parents != len(node.parents):
                parent = sample_from(dag.nodes[:idx])  # Sample from already processed nodes
                node.parents.append(parent)

        return dag


class BinaryTreeDAGGen(DAGGen):
    """Generate a DAG structured as a binary tree with configurable depth.

    Generates a DAG starting from a single sink node and building upward
    by randomly choosing between unary (single parent) and binary (two parents)
    nodes. Uses 85% unary and 15% binary probabilities.
    """

    def __init__(self, depth: int):
        """Initialize BinaryTreeDAGGen.

        Args:
            depth: The depth of the tree (number of levels from sink to sources).
                   depth=1 means just source nodes.
                   depth=2 means operation nodes with source parents.
        """
        self.depth = max(1, depth)

    def sample_dag(self, **kwargs) -> 'DAG':
        """Generate a binary tree DAG starting from the sink node.

        Returns:
            DAG: A DAG structured as a binary tree
        """
        if self.depth < 1:
            raise GenerationError("DAG depth must be at least 1")

        if self.depth == 1:
            # Special case: just source nodes
            sink_node = Node(name="Node_0", num_parents=0)
            return DAG(nodes=[sink_node])

        dag = DAG(nodes=[])
        root_deg = sample_from_with_weights([(1, 0.85), (2, 0.15)])
        root_node = Node(name=f"Node_0", num_parents=root_deg)
        dag.nodes.append(root_node)
        
        pos, num_nodes = 0, 1
        while pos < num_nodes:
            node = dag.nodes[pos]
            for _ in range(node.num_parents):
                parent_deg = sample_from_with_weights([(1, 0.85), (2, 0.15)]) if pos < self.depth - 2 else 0
                parent = Node(name=f"Node_{num_nodes}", num_parents=parent_deg)
                node.parents.append(parent)

                dag.nodes.append(parent)
                num_nodes += 1
            pos += 1
        
        dag.nodes = list(reversed(dag.nodes))  # Reverse to have sources first and sink last
        return dag

if __name__ == "__main__":
    dag = SingleSinkDAGGen(n0=20, n1=20, n2=30).sample_dag()
    dag = BinaryTreeDAGGen(depth=5).sample_dag()

