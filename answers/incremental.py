"""Exact samplers that read one label at a time.

Both classes suit a source whose samples arrive in batches, such as a
language model: pass the labels to ``feed`` in the order in which they
were requested. It returns an output as soon as one is complete and
``None`` otherwise. Labels left over in a batch count for the next output.
A label can be any hashable value except ``None``.
"""


class CollisionMapCFTP:
    """Algorithm 1. Returns exact samples from q_k, given IID labels."""

    def __init__(self, k: int):
        self.k = k
        self.counts = {}
        self.default = None
        self.exceptions = None

    def feed(self, label):
        """Read one label and return the finished output, if any."""
        seen = self.counts.get(label, 0) + 1
        self.counts[label] = seen
        if seen < self.k:
            return None
        # The label wins its block. The block's map fixes every other
        # label of the block and sends all remaining ones to the winner.
        losers = [x for x in self.counts if x != label]
        self.counts = {}
        if self.exceptions is None:
            self.default = label
            self.exceptions = {x: x for x in losers}
        else:
            old, default = self.exceptions, self.default
            self.default = old.get(label, default)
            values = {x: old.get(x, default) for x in losers}
            self.exceptions = {
                x: value
                for x, value in values.items()
                if value != self.default
            }
        if self.exceptions:
            return None
        self.exceptions = None
        return self.default


class EarlyAbortRejection:
    """Returns a label once k consecutive labels of an attempt agree."""

    def __init__(self, k: int):
        self.k = k
        self.first = None
        self.agreeing = 0

    def feed(self, label):
        """Read one label and return the finished output, if any."""
        if self.agreeing and label != self.first:
            self.agreeing = 0
            return None
        self.first = label
        self.agreeing += 1
        if self.agreeing < self.k:
            return None
        self.agreeing = 0
        return label
