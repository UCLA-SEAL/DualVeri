"""
Define the expression classes used in 
"""

class NotImplementedError(Exception):
    """Exception raised for unimplemented expression types."""
    pass

class GenerationError(Exception):
    """Custom exception for errors during expression generation."""
    pass

class TableSchemaInvalidError(GenerationError):
    """Exception raised when a table schema is invalid."""
    def __init__(self, message):
        super().__init__(message)

class TableNotExistError(GenerationError):
    """Exception raised when a referenced table does not exist."""
    def __init__(self, table_name: str):
        super().__init__(f"Table '{table_name}' does not exist.")

class ColumnNotExistError(GenerationError):
    """Exception raised when a referenced column does not exist."""
    def __init__(self, column_name: str, table_name: str = None):
        if table_name:
            message = f"Column '{column_name}' does not exist in table '{table_name}'."
        else:
            message = f"Column '{column_name}' does not exist."
        super().__init__(message)

class AmbiguousColumnError(GenerationError):
    """Exception raised when a column reference is ambiguous."""
    def __init__(self, column_name: str):
        super().__init__(f"Column reference '{column_name}' is ambiguous among multiple tables.")

class UnexpectedError(GenerationError):
    """Exception raised for unexpected errors during generation."""
    def __init__(self, details: str):
        super().__init__(f"An unexpected error occurred: {details}")

class UnsupportedVersionError(GenerationError):
    """Exception raised when an op is not supported in the target PySpark version."""
    def __init__(self, op_name: str, required: str, actual: str):
        super().__init__(f"{op_name} requires PySpark >= {required}, but target version is {actual}")